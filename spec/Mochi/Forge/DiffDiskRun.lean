import Mochi.Forge.DiffDisk
import Mochi.Disk.OwnSearch
import Mochi.Forge.SiteLines
import Mochi.Forge.SitePl5
import Mochi.Forge.SitePl5F

/-!
# C16-R-disk S1: the site's diffs, one change at a time

`diffsD` writes the site's `diffs` (each landed change's diff as hunks, with
each line's text and each file's path) from four reads:

* `get`: one change decoded (the mapped index's `changeAtMS`);
* `ws p`: the ids of the changes that write key `p`, in store order;
* `past a`: the causal past of change `a` (the mapped dependency tables'
  `pastOf`);
* `own`: one row per change with texts, its first text id (`ownRows`).

Nothing else of the store is read, and a change's entry holds only that
change's diff and the changes whose lines it shows.

**`diffsD_eq`**: with those reads being the loaded store's, the text ids
increasing (`TextMono`, checked by `ownPass`) and `own` sorted (checked), it is
`diffsOf (siteJTH (hunkRows 3) st fl)`, the diffs `mochi forge site --lines`
prints.
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Thin (storeOfT expandT)
open Mochi.Disk (ownRows textIds TextMono ownerOf textOwn ownerOfA SortedA monoF)

/-! ## The one pass: owner rows and the order check -/

structure OwnS where
  ok : Bool
  prev : Option Nat
  rows : Array (Nat × ChangeId)

def ownStep (get : ChangeId → Option CObj) (s : OwnS) (i : ChangeId) : OwnS :=
  match get i with
  | none => s
  | some o =>
    let m := (o.texts.map (·.1)).foldl monoF (s.ok, s.prev)
    ⟨m.1, m.2, match o.texts.head? with
      | some t => s.rows.push (t.1, o.id)
      | none => s.rows⟩

theorem ownPass_spec (get : ChangeId → Option CObj) : ∀ (L : List ChangeId) (s : OwnS),
    ((L.foldl (ownStep get) s).ok, (L.foldl (ownStep get) s).prev) =
        (textIds (L.filterMap get)).foldl monoF (s.ok, s.prev) ∧
      (L.foldl (ownStep get) s).rows.toList = s.rows.toList ++ ownRows (L.filterMap get)
  | [], s => by simp [textIds, ownRows]
  | i :: L, s => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ownPass_spec get L (ownStep get s i)
    cases hg : get i with
    | none =>
      have hs : ownStep get s i = s := by simp [ownStep, hg]
      rw [hs] at h1 h2 ⊢
      simp only [List.filterMap_cons, hg]
      exact ⟨h1, h2⟩
    | some o =>
      have hs : ownStep get s i = ⟨((o.texts.map (·.1)).foldl monoF (s.ok, s.prev)).1,
          ((o.texts.map (·.1)).foldl monoF (s.ok, s.prev)).2, match o.texts.head? with
            | some t => s.rows.push (t.1, o.id)
            | none => s.rows⟩ := by simp [ownStep, hg]
      rw [hs] at h1 h2 ⊢
      simp only [List.filterMap_cons, hg]
      refine ⟨?_, ?_⟩
      · rw [h1]; unfold textIds; rw [List.flatMap_cons, List.foldl_append]
      · rw [h2]
        unfold ownRows
        rw [List.filterMap_cons]
        cases ht : o.texts.head? with
        | none => simp
        | some t => simp

/-- **The pass checks the order and collects the rows.** -/
theorem ownPass_ok (get : ChangeId → Option CObj) (L : List ChangeId)
    (h : (L.foldl (ownStep get) ⟨true, none, #[]⟩).ok = true) : TextMono (L.filterMap get) := by
  have e := (ownPass_spec get L ⟨true, none, #[]⟩).1
  have : ((textIds (L.filterMap get)).foldl monoF (true, none)).1 = true := by
    rw [← e]; exact h
  exact (Mochi.Disk.monoF_pairwise _ _ _ this).2.2

theorem ownPass_rows (get : ChangeId → Option CObj) (L : List ChangeId) :
    (L.foldl (ownStep get) ⟨true, none, #[]⟩).rows.toList = ownRows (L.filterMap get) := by
  rw [(ownPass_spec get L ⟨true, none, #[]⟩).2]; rfl

/-! ## One change's entry -/

/-- The reads a page uses. -/
structure DiskV where
  get : ChangeId → Option CObj
  ws : Path → List ChangeId
  past : ChangeId → Std.HashSet ChangeId
  own : Array (Nat × ChangeId)

/-- The change's diff, per written file (`diffRowsP`). -/
def filesD (V : DiskV) (o : CObj) : DiffL :=
  let P := V.past o.id
  (Agent.keys (expandT o : Change R)).filterMap fun k => match k with
    | ["f", n] => n.toNat?.bind fun f => (diffOfI (V.ws (fileKey f)) V.get P.contains o f).map (f, ·)
    | _ => none

/-- The line ids a page shows. -/
def rowIds (rows : DiffL) : List Nat := rows.flatMap fun x => x.2.map (·.1)

/-- An owner's texts as a map. -/
def textMap (o : CObj) : Std.HashMap Nat ByteArray :=
  o.texts.foldr (fun (p : Nat × ByteArray) m => m.insert p.1 p.2) {}

/-- The page's owners, each decoded once. -/
def pageCache (get : ChangeId → Option CObj) (own : Array (Nat × ChangeId)) (rows : DiffL) :
    List (ChangeId × Std.HashMap Nat ByteArray) :=
  (((rowIds rows).filterMap (ownerOfA own)).eraseDups).filterMap fun c => (get c).map fun o => (c, textMap o)

/-- A line's text, from the page's owners. -/
def txOf (own : Array (Nat × ChangeId)) (cache : List (ChangeId × Std.HashMap Nat ByteArray)) (x : Nat) :
    Option ByteArray :=
  (ownerOfA own x).bind fun c => (cache.lookup c).bind fun m => m[x]?

def rowJD (tx : Nat → Option ByteArray) (pm : Option (Std.HashMap Nat (List String))) (f : Nat)
    (ls : List (Nat × LineKind)) : J :=
  J.obj [("inode", .num f), ("path", match pathIn pm f with | some p => strsJ p | none => .null),
    ("lines", .arr (ls.map fun (x, k) => J.obj [("id", .num x), ("kind", .str k.name),
      ("text", .str (rowTextI tx x))]))]

/-- One landed change's entry of the site's `diffs`. -/
def entryD (V : DiskV) (pm : Option (Std.HashMap Nat (List String))) (o : CObj) : J :=
  let rows := hunkRowsF 3 (filesD V o)
  let cache := pageCache V.get V.own rows
  J.obj [("change", .num o.id), ("files", .arr (rows.map fun x => rowJD (txOf V.own cache) pm x.1 x.2))]

/-- **The site's diffs**: the landed changes' entries in store order. -/
def diffsD (V : DiskV) (pm : Option (Std.HashMap Nat (List String))) (order : List ChangeId)
    (isMain : ChangeId → Bool) : List J :=
  (order.filter isMain).filterMap fun i => (V.get i).map (entryD V pm)

/-! ## Proofs -/

theorem lookup_cache {β} (g : ChangeId → Option β) (c : ChangeId) : ∀ owners : List ChangeId,
    (owners.filterMap fun c => (g c).map (c, ·)).lookup c = if c ∈ owners then g c else none
  | [] => by simp [List.lookup]
  | d :: ds => by
    have ih := lookup_cache g c ds
    rw [List.filterMap_cons]
    cases hd : g d with
    | none =>
      simp only [Option.map_none, ih]
      by_cases e : c = d
      · subst e; simp [hd]
      · simp [e]
    | some o =>
      simp only [Option.map_some, List.lookup_cons, ih]
      by_cases e : c = d
      · subst e; simp [hd]
      · have : (c == d) = false := by simp [e]
        simp [this, e]

theorem textMap_get (o : CObj) (x : Nat) : (textMap o)[x]? = o.texts.lookup x := by
  unfold textMap
  rw [Mochi.Disk.foldr_ins_get]
  simp

theorem pageTexts_eq (get : ChangeId → Option CObj) (own : Array (Nat × ChangeId)) (hs : SortedA own)
    (rows : DiffL) (x : Nat) (hx : x ∈ rowIds rows) :
    txOf own (pageCache get own rows) x = textOwn get own.toList x := by
  unfold txOf pageCache textOwn
  rw [Mochi.Disk.ownerOfA_eq own hs x]
  cases ho : ownerOf own.toList x with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    have e : ∀ c, (get c).map (fun o => (c, textMap o)) = ((fun c => (get c).map textMap) c).map (c, ·) := by
      intro c; simp only; cases get c <;> rfl
    simp only [e]
    rw [lookup_cache (fun c => (get c).map textMap)]
    have hc : c ∈ ((rowIds rows).filterMap (ownerOfA own)).eraseDups := by
      rw [List.mem_eraseDups]
      exact List.mem_filterMap.2 ⟨x, hx, by rw [Mochi.Disk.ownerOfA_eq own hs x, ho]⟩
    simp only [hc, ↓reduceIte]
    cases get c with
    | none => rfl
    | some o => simp [textMap_get]

theorem rowTextI_congr {tx tx' : Nat → Option ByteArray} {x : Nat} (h : tx x = tx' x) :
    rowTextI tx x = rowTextI tx' x := by
  unfold rowTextI Api.lineText Views.lineText
  simp only [h]

/-- The reads are the loaded store's. -/
structure DiskOK (st : FState) (V : DiskV) : Prop where
  get : ∀ i, V.get i = st.changes[i]?
  ws : ∀ p, V.ws p = (writersIx st).getD p []
  past : ∀ a ∈ st.storeOrder.toList, (V.past a).contains = reachB (depPairs (storeOfT st)) a
  own : V.own.toList = ownRows (LogF.objsOf st)
  sorted : SortedA V.own
  mono : TextMono (LogF.objsOf st)

theorem filesD_eq (st : FState) (I : st.Inv) (V : DiskV) (D : DiskOK st V) (o : CObj)
    (ho : o.id ∈ st.storeOrder.toList) : filesD V o = diffRowsP (storeOfT st) (expandT o) := by
  have hG : V.get = fun i => st.changes[i]? := funext D.get
  have hW : V.ws = fun p => (writersIx st).getD p [] := funext D.ws
  have hP := D.past o.id ho
  unfold filesD diffRowsP
  simp only [hG, hW, hP, diffOfI_eq st I]
  rfl

theorem filterMap_filter_ids {β} (g : ChangeId → Option CObj) (e : CObj → β) (p : ChangeId → Bool)
    (hg : ∀ i o, g i = some o → o.id = i) : ∀ L : List ChangeId,
    (L.filter p).filterMap (fun i => (g i).map e) = ((L.filterMap g).filter fun o => p o.id).map e
  | [] => rfl
  | i :: L => by
    have ih := filterMap_filter_ids g e p hg L
    cases hgi : g i with
    | none =>
      cases hp : p i <;> simp [hp, hgi, ih]
    | some o =>
      have hid := hg i o hgi
      cases hp : p i <;> simp [hp, hgi, ih, hid]

theorem rowsJD_eq (st : FState) (tx : Nat → Option ByteArray) (pm : Option (Std.HashMap Nat (List String)))
    (rows : DiffL) (h : ∀ y ∈ rowIds rows, rowTextI tx y = lineTextOf st y) :
    rows.map (fun x => rowJD tx pm x.1 x.2) = rows.map (fun x => rowJ st pm x.1 x.2) := by
  apply List.map_congr_left
  intro x hx
  unfold rowJD rowJ
  have e : (x.2.map fun (y, k) => J.obj [("id", .num y), ("kind", .str k.name), ("text", .str (rowTextI tx y))]) =
      (x.2.map fun (y, k) => J.obj [("id", .num y), ("kind", .str k.name), ("text", .str (lineTextOf st y))]) := by
    apply List.map_congr_left
    intro yk hy
    obtain ⟨y, k⟩ := yk
    simp only
    rw [h y (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨(y, k), hy, rfl⟩⟩)]
  rw [e]
  rfl

/-- **`diffsD` is the site's diffs.** -/
theorem diffsD_eq {ob lb : Bytes} {st : FState} (hl : FState.load ob lb = .ok st) (I : st.Inv)
    (V : DiskV) (D : DiskOK st V) (fl : Option (List (ChangeId × List Flag)))
    (pm : Option (Std.HashMap Nat (List String)))
    (hpm : pm = (files (srcWith st (storeOfT st))).map pathMap)
    (isMain : ChangeId → Bool) (hm : ∀ i, isMain i = decide (i ∈ mainOf st)) :
    diffsD V pm st.storeOrder.toList isMain = diffsOf (siteJTH (hunkRows 3) st fl) := by
  have hR : diffsOf (siteJTH (hunkRows 3) st fl) =
      ((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map fun c =>
        J.obj [("change", .num c.id), ("files", .arr ((hunkRows 3 (diffRowsP (storeOfT st) c)).map
          fun x => rowJ st ((files (srcWith st (storeOfT st))).map pathMap) x.1 x.2))] := by
    unfold siteJTH siteJR
    simp [diffsOf]
  rw [hR]
  unfold diffsD
  rw [filterMap_filter_ids V.get (entryD V pm) isMain (fun i o h => I.chgId i o (by rw [← D.get i]; exact h))]
  have hO : st.storeOrder.toList.filterMap V.get = LogF.objsOf st := by
    unfold LogF.objsOf; congr 1; funext i; exact D.get i
  rw [hO, LogF.storeOfT_objs, List.filter_map, List.map_map]
  have hf : ((LogF.objsOf st).filter fun o => isMain o.id) =
      (LogF.objsOf st).filter ((fun c : Change R => decide (c.id ∈ mainOf st)) ∘ expandT) := by
    congr 1; funext o; simp only [Function.comp, hm]; rfl
  rw [hf]
  apply List.map_congr_left
  intro o hoM
  have hoS : o ∈ LogF.objsOf st := (List.mem_filter.1 hoM).1
  have hoid : o.id ∈ st.storeOrder.toList := by
    unfold LogF.objsOf at hoS
    obtain ⟨c, hc, hco⟩ := List.mem_filterMap.1 hoS
    rw [I.chgId c o hco]; exact hc
  simp only [Function.comp]
  unfold entryD
  simp only
  rw [← LogF.storeOfT_objs, hunkRowsF_eq, filesD_eq st I V D o hoid, hpm]
  have hT := rowText_eq hl I D.mono
  rw [rowsJD_eq st _ _ _ fun y hy => by
    rw [← hT]
    apply rowTextI_congr
    rw [pageTexts_eq _ _ D.sorted _ y hy, D.own, show V.get = fun c => st.changes[c]? from funext D.get]]
  rfl

/-! ## Sharing decoded line ops between pages

Consecutive changes mostly write the same files, so a page's writers are mostly
the previous page's. `step` keeps their line ops (`groupC`, no texts) in a cache
emptied when it reaches `cap` entries; `CacheOK` (every entry is its change's
ops) holds throughout (`step_ok`), so each page is `entryD`'s.
-/

abbrev GCache := Std.HashMap ChangeId Mochi.Remote.Flat.Groups

/-- `LinesS.placeRun` from the start, through the site's cursor state (`placeFast_eq`). -/
def placeFast (l : List Lines.Op) : Option Mochi.Lines.State :=
  (LinesS.CS.CT.placeRunT l LinesS.CS.CT.empty).map fun t => (LinesS.CS.toA t.c).toList

theorem placeFast_eq (l : List Lines.Op) : placeFast l = LinesS.placeRun l [] := by
  unfold placeFast
  have h1 := (LinesS.CS.CT.placeRunT_ok l LinesS.CS.CT.empty LinesS.CS.CT.empty_ok.1 LinesS.CS.CT.empty_ok.2).1
  have h2 := (LinesS.CS.placeRunD_ok l LinesS.CS.empty LinesS.CS.empty_inv).1
  have h3 := LinesS.placeRunA_eq l #[]
  rw [← LinesS.placeRunB_eq] at h3
  have e : (LinesS.CS.CT.placeRunT l LinesS.CS.CT.empty).map (fun t => (LinesS.CS.toA t.c).toList) =
      (((LinesS.CS.CT.placeRunT l LinesS.CS.CT.empty).map (·.c)).map LinesS.CS.toA).map (·.toList) := by
    simp [Option.map_map, Function.comp_def]
  rw [e, h1]
  show ((LinesS.CS.placeRunD l LinesS.CS.empty).map LinesS.CS.toA).map (·.toList) = _
  rw [h2, LinesS.CS.empty_toA, h3]

/-- `diffOfI` from the writers' line ops. -/
def diffOfIG (ws : List ChangeId) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (inP : ChangeId → Bool)
    (o : CObj) (f : Nat) : Option (List (Nat × LineKind)) := do
  let p := fileKey f
  let gs := (ws.filter fun i => i == o.id || inP i).filterMap gr
  let st ← placeFast (gs.flatMap fun g => g.getD p [])
  let ins := insSet (expandT o) p
  let dels := delSet (expandT o) p
  pure (st.filterMap fun (x, live) =>
    if ins.contains x then (if live then some (x, .added) else none)
    else if dels.contains x then some (x, .removed)
    else if live then some (x, .kept) else none)

theorem diffOfIG_eq (ws : List ChangeId) (get : ChangeId → Option CObj) (inP : ChangeId → Bool) (o : CObj) (f : Nat) :
    diffOfIG ws (fun i => (get i).map Mochi.Remote.Flat.groupC) inP o f = diffOfI ws get inP o f := by
  unfold diffOfIG diffOfI
  rw [← List.map_filterMap]
  simp only [List.flatMap_map, placeFast_eq]

def filesDG (V : DiskV) (P : Std.HashSet ChangeId) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (o : CObj) : DiffL :=
  (Agent.keys (expandT o : Change R)).filterMap fun k => match k with
    | ["f", n] => n.toNat?.bind fun f => (diffOfIG (V.ws (fileKey f)) gr P.contains o f).map (f, ·)
    | _ => none

/-- The ids a page's diff reads: of each file's writers, those the kept placement has not placed. -/
def need (V : DiskV) (P : Std.HashSet ChangeId) (o : CObj)
    (pc : Std.HashMap Path (List ChangeId × LinesS.CS.CT)) : List ChangeId :=
  (Agent.keys (expandT o : Change R)).flatMap fun k => match k with
    | ["f", n] => match n.toNat? with
      | some f =>
        let W := (V.ws (fileKey f)).filter fun i => i == o.id || P.contains i
        match pc[fileKey f]? with
        | some (L, _) => if W.take L.length == L then W.drop L.length else W
        | none => W
      | none => []
    | _ => []

/-! ### Each file's placement, kept between pages

A page places the line ops of the file's writers in its past, in store order. The
next page that writes the file mostly has the same writers and more, so `placeK`
keeps each file's placed state with the writers it placed, and when they begin
the page's writers it places only the rest (`List.foldlM_append`). `PCOK`: every
kept state is the placement of its writers' ops. -/

abbrev CTS := LinesS.CS.CT
abbrev PCache := Std.HashMap Path (List ChangeId × CTS)

/-- The line ops at `p` of the writers `L`, in order. -/
def opsOf (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (p : Path) (L : List ChangeId) : List Lines.Op :=
  (L.filterMap gr).flatMap fun g => g.getD p []

theorem opsOf_append (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (p : Path) (L R : List ChangeId) :
    opsOf gr p (L ++ R) = opsOf gr p L ++ opsOf gr p R := by
  simp [opsOf, List.filterMap_append, List.flatMap_append]

def PCOK (G : ChangeId → Option Mochi.Remote.Flat.Groups) (pc : PCache) : Prop :=
  ∀ p L t, pc[p]? = some (L, t) → LinesS.CS.CT.placeRunT (opsOf G p L) LinesS.CS.CT.empty = some t

/-- Keep a file's placed state (emptying the cache at `capP` files). -/
def keepP (capP : Nat) (pc : PCache) (p : Path) (W : List ChangeId) : Option CTS → PCache
  | some t => (if capP ≤ pc.size then ({} : PCache) else pc).insert p (W, t)
  | none => pc

/-- Place `p`'s ops of the writers `W`, from the kept state when its writers begin `W`. -/
def placeK (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat) (pc : PCache) (p : Path)
    (W : List ChangeId) : Option CTS × PCache :=
  match pc[p]? with
  | some (L, t) =>
    if W.take L.length == L then
      let pc' := pc.erase p
      let r := LinesS.CS.CT.placeRunT (opsOf gr p (W.drop L.length)) t
      (r, keepP capP pc' p W r)
    else
      let r := LinesS.CS.CT.placeRunT (opsOf gr p W) LinesS.CS.CT.empty
      (r, keepP capP pc p W r)
  | none =>
    let r := LinesS.CS.CT.placeRunT (opsOf gr p W) LinesS.CS.CT.empty
    (r, keepP capP pc p W r)

theorem keep_ok (G : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat) (pc : PCache) (hp : PCOK G pc)
    (p : Path) (W : List ChangeId) (r : Option CTS)
    (hr : ∀ t, r = some t → LinesS.CS.CT.placeRunT (opsOf G p W) LinesS.CS.CT.empty = some t) :
    PCOK G (keepP capP pc p W r) := by
  cases r with
  | none => exact hp
  | some t =>
    intro q L u hq
    unfold keepP at hq
    rw [Std.HashMap.getElem?_insert] at hq
    split at hq
    · rename_i e
      have e' : p = q := by simpa using e
      subst e'; cases hq; exact hr t rfl
    · split at hq
      · simp at hq
      · exact hp q L u hq

theorem erase_ok (G : ChangeId → Option Mochi.Remote.Flat.Groups) (pc : PCache) (hp : PCOK G pc) (p : Path) :
    PCOK G (pc.erase p) := by
  intro q L u hq
  rw [Std.HashMap.getElem?_erase] at hq
  split at hq
  · simp at hq
  · exact hp q L u hq

theorem placeK_ok (G : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat) (pc : PCache) (hp : PCOK G pc)
    (p : Path) (W : List ChangeId) :
    (placeK G capP pc p W).1 = LinesS.CS.CT.placeRunT (opsOf G p W) LinesS.CS.CT.empty ∧
      PCOK G (placeK G capP pc p W).2 := by
  unfold placeK
  cases hq : pc[p]? with
  | none => exact ⟨rfl, keep_ok G capP pc hp p W _ fun t h => h⟩
  | some Lt =>
    obtain ⟨L, t⟩ := Lt
    simp only
    split
    · rename_i hpre
      have hW : W = L ++ W.drop L.length := by
        have := List.take_append_drop L.length W
        rw [show W.take L.length = L from by simpa using hpre] at this
        exact this.symm
      have e : LinesS.CS.CT.placeRunT (opsOf G p (W.drop L.length)) t =
          LinesS.CS.CT.placeRunT (opsOf G p W) LinesS.CS.CT.empty := by
        conv => rhs; rw [hW]
        unfold LinesS.CS.CT.placeRunT
        rw [opsOf_append, List.foldlM_append]
        have h0 := hp p L t hq
        unfold LinesS.CS.CT.placeRunT at h0
        rw [h0]; rfl
      exact ⟨e, keep_ok G capP _ (erase_ok G pc hp p) p W _ fun u h => by rw [← e]; exact h⟩
    · exact ⟨rfl, keep_ok G capP pc hp p W _ fun t h => h⟩

/-- A file's rows from its placed state. -/
def labelsOf (o : CObj) (p : Path) (st : List (Nat × Bool)) : List (Nat × LineKind) :=
  let ins := insSet (expandT o) p
  let dels := delSet (expandT o) p
  st.filterMap fun (x, live) =>
    if ins.contains x then (if live then some (x, .added) else none)
    else if dels.contains x then some (x, .removed)
    else if live then some (x, .kept) else none

theorem diffOfIG_lab (ws : List ChangeId) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (inP : ChangeId → Bool)
    (o : CObj) (f : Nat) :
    diffOfIG ws gr inP o f =
      (LinesS.CS.CT.placeRunT (opsOf gr (fileKey f) (ws.filter fun i => i == o.id || inP i)) LinesS.CS.CT.empty).map
        fun t => labelsOf o (fileKey f) (LinesS.CS.toA t.c).toList := by
  cases h : LinesS.CS.CT.placeRunT (opsOf gr (fileKey f) (ws.filter fun i => i == o.id || inP i)) LinesS.CS.CT.empty <;>
    simp [diffOfIG, placeFast, labelsOf, opsOf] at h ⊢ <;> simp [h]

/-- One file of a page through the placement cache. -/
def fileP (V : DiskV) (P : Std.HashSet ChangeId) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat)
    (o : CObj) (s : PCache × List (Nat × List (Nat × LineKind))) (k : Path) :
    PCache × List (Nat × List (Nat × LineKind)) :=
  match k with
  | ["f", n] => match n.toNat? with
    | some f =>
      let W := (V.ws (fileKey f)).filter fun i => i == o.id || P.contains i
      let r := placeK gr capP s.1 (fileKey f) W
      (r.2, match r.1 with
        | some t => (f, labelsOf o (fileKey f) (LinesS.CS.toA t.c).toList) :: s.2
        | none => s.2)
    | none => s
  | _ => s

theorem filesP_go (V : DiskV) (P : Std.HashSet ChangeId) (G : ChangeId → Option Mochi.Remote.Flat.Groups)
    (capP : Nat) (o : CObj) : ∀ (ks : List Path) (pc : PCache) (acc : List (Nat × List (Nat × LineKind))),
    PCOK G pc →
      (ks.foldl (fileP V P G capP o) (pc, acc)).2.reverse = acc.reverse ++ (ks.filterMap fun k => match k with
        | ["f", n] => n.toNat?.bind fun f => (diffOfIG (V.ws (fileKey f)) G P.contains o f).map (f, ·)
        | _ => none) ∧
      PCOK G (ks.foldl (fileP V P G capP o) (pc, acc)).1
  | [], pc, acc, h => by simp [h]
  | k :: ks, pc, acc, h => by
    rw [List.foldl_cons]
    have hstep : ∃ pc' acc', fileP V P G capP o (pc, acc) k = (pc', acc') ∧ PCOK G pc' ∧
        acc'.reverse = acc.reverse ++ (match k with
          | ["f", n] => n.toNat?.bind fun f => (diffOfIG (V.ws (fileKey f)) G P.contains o f).map (f, ·)
          | _ => none).toList := by
      unfold fileP
      split
      · rename_i n
        cases hn : n.toNat? with
        | none => exact ⟨pc, acc, rfl, h, by simp⟩
        | some f =>
          simp only
          obtain ⟨e1, e2⟩ := placeK_ok G capP pc h (fileKey f) ((V.ws (fileKey f)).filter fun i => i == o.id || P.contains i)
          refine ⟨_, _, rfl, e2, ?_⟩
          rw [e1]
          simp only [Option.bind_some, diffOfIG_lab]
          cases LinesS.CS.CT.placeRunT _ _ <;> simp
      · exact ⟨pc, acc, rfl, h, by simp⟩
    obtain ⟨pc', acc', he, hok, hacc⟩ := hstep
    rw [he]
    obtain ⟨r1, r2⟩ := filesP_go V P G capP o ks pc' acc' hok
    refine ⟨?_, r2⟩
    rw [r1, hacc, List.filterMap_cons]
    cases (match k with
      | ["f", n] => n.toNat?.bind fun f => (diffOfIG (V.ws (fileKey f)) G P.contains o f).map (f, ·)
      | _ => none) <;> simp

/-- A page's rows through the placement cache. -/
def filesDP (V : DiskV) (P : Std.HashSet ChangeId) (gr : ChangeId → Option Mochi.Remote.Flat.Groups) (capP : Nat)
    (pc : PCache) (o : CObj) : PCache × DiffL :=
  let r := (Agent.keys (expandT o : Change R)).foldl (fileP V P gr capP o) (pc, [])
  (r.1, r.2.reverse)

theorem filesDP_eq (V : DiskV) (P : Std.HashSet ChangeId) (G : ChangeId → Option Mochi.Remote.Flat.Groups)
    (capP : Nat) (pc : PCache) (h : PCOK G pc) (o : CObj) :
    (filesDP V P G capP pc o).2 = filesDG V P G o ∧ PCOK G (filesDP V P G capP pc o).1 := by
  obtain ⟨r1, r2⟩ := filesP_go V P G capP o (Agent.keys (expandT o : Change R)) pc [] h
  exact ⟨by unfold filesDP filesDG; simpa using r1, r2⟩

/-- The caches: writers' line ops, owners' texts (and how many texts they hold). -/
structure CacheS where
  g : GCache
  t : Std.HashMap ChangeId (Std.HashMap Nat ByteArray)
  tn : Nat
  pc : PCache

def CacheOK (V : DiskV) (c : CacheS) : Prop :=
  (∀ i g, c.g[i]? = some g → (V.get i).map Mochi.Remote.Flat.groupC = some g) ∧
  (∀ i m, c.t[i]? = some m → (V.get i).map textMap = some m) ∧
  PCOK (fun i => (V.get i).map Mochi.Remote.Flat.groupC) c.pc

def grOf (V : DiskV) (c : CacheS) (i : ChangeId) : Option Mochi.Remote.Flat.Groups :=
  match c.g[i]? with
  | some g => some g
  | none => (V.get i).map Mochi.Remote.Flat.groupC

theorem grOf_eq {V : DiskV} {c : CacheS} (h : CacheOK V c) (i : ChangeId) :
    grOf V c i = (V.get i).map Mochi.Remote.Flat.groupC := by
  unfold grOf
  cases hc : c.g[i]? with
  | none => rfl
  | some g => exact (h.1 i g hc).symm

def tmOf (V : DiskV) (c : CacheS) (i : ChangeId) : Option (Std.HashMap Nat ByteArray) :=
  match c.t[i]? with
  | some m => some m
  | none => (V.get i).map textMap

theorem tmOf_eq {V : DiskV} {c : CacheS} (h : CacheOK V c) (i : ChangeId) :
    tmOf V c i = (V.get i).map textMap := by
  unfold tmOf
  cases hc : c.t[i]? with
  | none => rfl
  | some m => exact (h.2.1 i m hc).symm

/-- A line's text through the caches. -/
def txC (V : DiskV) (c : CacheS) (x : Nat) : Option ByteArray :=
  (ownerOfA V.own x).bind fun o => (tmOf V c o).bind fun m => m[x]?

theorem txC_eq {V : DiskV} {c : CacheS} (h : CacheOK V c) (hs : SortedA V.own) (x : Nat) :
    txC V c x = textOwn V.get V.own.toList x := by
  unfold txC textOwn
  rw [Mochi.Disk.ownerOfA_eq _ hs]
  cases ownerOf V.own.toList x with
  | none => rfl
  | some o =>
    simp only [Option.bind_some, tmOf_eq h]
    cases V.get o with
    | none => rfl
    | some ob => simp [textMap_get]

def fillStep (V : DiskV) (cap : Nat) (c : CacheS) (i : ChangeId) : CacheS :=
  if c.g.contains i then c else
  match (V.get i).map Mochi.Remote.Flat.groupC with
  | some g => { c with g := (if cap ≤ c.g.size then ({} : GCache) else c.g).insert i g }
  | none => c

def fillT (V : DiskV) (c : CacheS) (i : ChangeId) : CacheS :=
  if c.t.contains i then c else
  match (V.get i).map textMap with
  | some m => { c with t := c.t.insert i m, tn := c.tn + m.size }
  | none => c

theorem ins_ok {β} (P : ChangeId → Option β) (m : Std.HashMap ChangeId β) (hm : ∀ j v, m[j]? = some v → P j = some v)
    (i : ChangeId) (v : β) (hv : P i = some v) : ∀ j w, (m.insert i v)[j]? = some w → P j = some w := by
  intro j w hj
  rw [Std.HashMap.getElem?_insert] at hj
  split at hj
  · rename_i e
    have e' : i = j := by simpa using e
    subst e'; cases hj; exact hv
  · exact hm j w hj

theorem fillStep_ok (V : DiskV) (cap : Nat) (c : CacheS) (h : CacheOK V c) (i : ChangeId) :
    CacheOK V (fillStep V cap c i) := by
  unfold fillStep
  split
  · exact h
  · split
    · rename_i g hg
      refine ⟨ins_ok _ _ ?_ i g hg, h.2⟩
      split
      · intro j v hj; simp at hj
      · exact h.1
    · exact h

theorem fillT_ok (V : DiskV) (c : CacheS) (h : CacheOK V c) (i : ChangeId) :
    CacheOK V (fillT V c i) := by
  unfold fillT
  split
  · exact h
  · split
    · rename_i m hm
      exact ⟨h.1, ins_ok _ _ h.2.1 i m hm, h.2.2⟩
    · exact h

theorem fill_ok (f : CacheS → ChangeId → CacheS) (V : DiskV) (hf : ∀ c, CacheOK V c → ∀ i, CacheOK V (f c i)) :
    ∀ (ids : List ChangeId) (c : CacheS), CacheOK V c → CacheOK V (ids.foldl f c)
  | [], _, h => h
  | i :: ids, c, h => fill_ok f V hf ids _ (hf c h i)

/-- Empty the texts cache. -/
def clearT (c : CacheS) : CacheS := { c with t := ∅, tn := 0 }

theorem clearT_ok (V : DiskV) (c : CacheS) (h : CacheOK V c) : CacheOK V (clearT c) :=
  ⟨h.1, fun i m hm => by simp [clearT] at hm, h.2.2⟩

/-- One page: fill the caches with its writers' ops, place its files from the kept states, fill the
owners' texts, then write its entry. -/
def step (V : DiskV) (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (c : CacheS) (i : ChangeId) :
    CacheS × Option J :=
  match V.get i with
  | none => (c, none)
  | some o =>
    let P := V.past o.id
    let c1 := (need V P o c.pc).foldl (fillStep V cap) c
    -- the kept states leave the cache record while the page extends them (no copies)
    let pc := c1.pc
    let c1 := { c1 with pc := {} }
    let fr := filesDP V P (grOf V c1) capP pc o
    let rows := hunkRowsF 3 fr.2
    -- the texts cache empties between pages past `capT` texts (never while a page fills it)
    let c1t := if capT ≤ c1.tn then clearT { c1 with pc := fr.1 } else { c1 with pc := fr.1 }
    let c2 := (((rowIds rows).filterMap (ownerOfA V.own)).eraseDups).foldl (fillT V) c1t
    (c2, some (J.obj [("change", .num o.id), ("files", .arr (rows.map fun x => rowJD (txC V c2) pm x.1 x.2))]))

theorem rowsJD_congr (tx tx' : Nat → Option ByteArray) (pm : Option (Std.HashMap Nat (List String))) (rows : DiffL)
    (h : ∀ y ∈ rowIds rows, tx y = tx' y) :
    rows.map (fun x => rowJD tx pm x.1 x.2) = rows.map (fun x => rowJD tx' pm x.1 x.2) := by
  apply List.map_congr_left
  intro x hx
  unfold rowJD
  have e : (x.2.map fun (y, k) => J.obj [("id", .num y), ("kind", .str k.name), ("text", .str (rowTextI tx y))]) =
      (x.2.map fun (y, k) => J.obj [("id", .num y), ("kind", .str k.name), ("text", .str (rowTextI tx' y))]) := by
    apply List.map_congr_left
    intro yk hy
    obtain ⟨y, k⟩ := yk
    simp only
    rw [rowTextI_congr (h y (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨(y, k), hy, rfl⟩⟩))]
  rw [e]

theorem step_ok (V : DiskV) (hs : SortedA V.own) (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat)
    (c : CacheS) (h : CacheOK V c) (i : ChangeId) :
    CacheOK V (step V pm cap capT capP c i).1 ∧ (step V pm cap capT capP c i).2 = (V.get i).map (entryD V pm) := by
  unfold step
  cases hg : V.get i with
  | none => exact ⟨h, rfl⟩
  | some o =>
    simp only [Option.map_some]
    have hc1 := fill_ok (fillStep V cap) V (fillStep_ok V cap) (need V (V.past o.id) o c.pc) c h
    generalize (need V (V.past o.id) o c.pc).foldl (fillStep V cap) c = c1 at hc1
    have hG : grOf V { c1 with pc := {} } = fun i => (V.get i).map Mochi.Remote.Flat.groupC :=
      funext (grOf_eq (V := V) (c := c1) hc1)
    rw [hG]
    obtain ⟨hf, hpc⟩ := filesDP_eq V (V.past o.id) _ capP c1.pc hc1.2.2 o
    have hf' : (filesDP V (V.past o.id) (fun i => (V.get i).map Mochi.Remote.Flat.groupC) capP c1.pc o).2 = filesD V o := by
      rw [hf]
      unfold filesDG filesD
      simp only [diffOfIG_eq]
    have hc1'' : CacheOK V { c1 with pc := (filesDP V (V.past o.id) (fun i => (V.get i).map Mochi.Remote.Flat.groupC) capP c1.pc o).1 } :=
      ⟨hc1.1, hc1.2.1, hpc⟩
    have hc1' : CacheOK V (if capT ≤ c1.tn then
        clearT { c1 with pc := (filesDP V (V.past o.id) (fun i => (V.get i).map Mochi.Remote.Flat.groupC) capP c1.pc o).1 }
      else { c1 with pc := (filesDP V (V.past o.id) (fun i => (V.get i).map Mochi.Remote.Flat.groupC) capP c1.pc o).1 }) := by
      split
      · exact clearT_ok V _ hc1''
      · exact hc1''
    rw [hf']
    have hc2 := fill_ok (fillT V) V (fillT_ok V)
      (((rowIds (hunkRowsF 3 (filesD V o))).filterMap (ownerOfA V.own)).eraseDups) _ hc1'
    refine ⟨hc2, ?_⟩
    unfold entryD
    simp only [Option.some.injEq]
    rw [rowsJD_congr (txC V _) (txOf V.own (pageCache V.get V.own (hunkRowsF 3 (filesD V o)))) pm _
      fun y hy => by rw [txC_eq hc2 hs, pageTexts_eq _ _ hs _ y hy]]

/-- The pages in order, through the caches. -/
def diffsDC (V : DiskV) (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) (order : List ChangeId)
    (isMain : ChangeId → Bool) : List J :=
  ((order.filter isMain).foldl (fun (c, acc) i => let r := step V pm cap capT capP c i
    (r.1, match r.2 with | some j => j :: acc | none => acc)) ((⟨{}, {}, 0, {}⟩ : CacheS), [])).2.reverse

theorem diffsDC_go (V : DiskV) (hs : SortedA V.own) (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat) :
    ∀ (L : List ChangeId) (c : CacheS) (acc : List J), CacheOK V c →
      (L.foldl (fun (c, acc) i => let r := step V pm cap capT capP c i
        (r.1, match r.2 with | some j => j :: acc | none => acc)) (c, acc)).2.reverse =
        acc.reverse ++ L.filterMap fun i => (V.get i).map (entryD V pm)
  | [], _, acc, _ => by simp
  | i :: L, c, acc, h => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := step_ok V hs pm cap capT capP c h i
    simp only
    rw [diffsDC_go V hs pm cap capT capP L _ _ h1, List.filterMap_cons, h2]
    cases V.get i with
    | none => rfl
    | some o => simp

/-- **Through the caches, the pages are `diffsD`'s.** -/
theorem diffsDC_eq (V : DiskV) (hs : SortedA V.own) (pm : Option (Std.HashMap Nat (List String))) (cap capT capP : Nat)
    (order : List ChangeId) (isMain : ChangeId → Bool) :
    diffsDC V pm cap capT capP order isMain = diffsD V pm order isMain := by
  unfold diffsDC diffsD
  rw [diffsDC_go V hs pm cap capT capP _ _ [] ⟨fun i g h => by simp at h, fun i m h => by simp at h,
    fun p L t h => by simp at h⟩]
  rfl

end Mochi.Forge.Site
