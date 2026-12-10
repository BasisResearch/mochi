import Mochi.Forge.SiteEnc

/-!
# C16-R-scale (b): each change's diff as hunks

Kiran's decision (2026-12-10): the site answer gives each landed change's diff as hunks with
3 lines of context; the hidden lines are loaded on demand (C16-R-fileat). Until now each diff
held the whole file at that change (Cove: 3.5 GB of the 3.6 GB answer), and the page draws no
kept line.

* `hunkS ctx ls`: the lines of a file's diff within `ctx` lines of an added or removed line, in
  order. `hunkS_chg`: every added and removed line is kept; `hunkS_sublist`: nothing else is
  added or reordered. `hunkF` looks only at the `2 ctx + 1` lines around each (`hunkF_eq`).
* `siteJTH h`: the site answer (`siteJR`, as `siteJT`) with each landed change's rows passed
  through `h`; `siteJTH id` is `siteJT` (`siteJTH_id`). The cache of `site-inc` keeps the whole
  rows, so its checks are as before.
* `siteTextG_eq`, `siteIncTextG_eq`, `siteIncJFG_eq`: `mochi forge site` and `site-inc` answer
  `siteJTH h` and `siteIncSpecG h`; Main passes `hunkRowsF 3`, which is `hunkRows 3`
  (`hunkRowsF_eq`).
-/

namespace Mochi.Forge.Site

open Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Forge.Json Mochi.Forge.Repo
open Mochi.Forge.Fast (OwnerIx ownerIx answerIx)
open Mochi.Forge.Thin (storeOfT)

/-! ## Hunks -/

/-- An added or removed line. -/
def chg : Nat × LineKind → Bool
  | (_, .kept) => false
  | _ => true

/-- Line `i` is within `ctx` lines of an added or removed line. -/
def nearS (ctx : Nat) (ls : List (Nat × LineKind)) (i : Nat) : Bool :=
  ls.zipIdx.any fun q => chg q.1 && decide (i ≤ q.2 + ctx) && decide (q.2 ≤ i + ctx)

/-- **A file's diff as hunks**: its lines within `ctx` lines of an added or removed line, in
order. -/
def hunkS (ctx : Nat) (ls : List (Nat × LineKind)) : List (Nat × LineKind) :=
  (ls.zipIdx.filter fun q => nearS ctx ls q.2).map (·.1)

/-- Each file of a change's diff as hunks. -/
def hunkRows (ctx : Nat) (r : DiffL) : DiffL := r.map fun x => (x.1, hunkS ctx x.2)

/-- **Hunks keep every added and removed line**, in order. -/
theorem hunkS_chg (ctx : Nat) (ls : List (Nat × LineKind)) : (hunkS ctx ls).filter chg = ls.filter chg := by
  unfold hunkS
  conv => rhs; rw [← List.zipIdx_map_fst 0 ls]
  rw [List.filter_map, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro q hq
  show (chg q.1 && nearS ctx ls q.2) = chg q.1
  cases hc : chg q.1
  · simp [hc]
  · simp only [Bool.true_and]
    unfold nearS
    rw [List.any_eq_true]
    exact ⟨q, hq, by simp [hc]⟩

/-- **Hunks are a sublist of the diff.** -/
theorem hunkS_sublist (ctx : Nat) (ls : List (Nat × LineKind)) : (hunkS ctx ls).Sublist ls := by
  unfold hunkS
  conv => rhs; rw [← List.zipIdx_map_fst 0 ls]
  exact (List.filter_sublist).map _

/-- `nearS` looking only at the `2 ctx + 1` lines around `i`. -/
def nearF (ctx : Nat) (a : Array (Nat × LineKind)) (i : Nat) : Bool :=
  (List.range (2 * ctx + 1)).any fun d => decide (ctx ≤ i + d) && (match a[i + d - ctx]? with
    | some q => chg q
    | none => false)

theorem nearF_eq (ctx : Nat) (ls : List (Nat × LineKind)) (i : Nat) : nearF ctx ls.toArray i = nearS ctx ls i := by
  unfold nearF nearS
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.getElem?_toArray]
  constructor
  · rintro ⟨d, hd, h1, h2⟩
    cases hq : ls[i + d - ctx]? with
    | none => rw [hq] at h2; cases h2
    | some q =>
      rw [hq] at h2
      refine ⟨(q, i + d - ctx), List.mem_zipIdx_iff_getElem?.2 hq, ⟨h2, ?_⟩, ?_⟩ <;> simp only [] <;> omega
  · rintro ⟨⟨q, j⟩, hm, ⟨h1, h2⟩, h3⟩
    have hq := List.mem_zipIdx_iff_getElem?.1 hm
    simp only at h1 h2 h3 hq
    refine ⟨j + ctx - i, by omega, by omega, ?_⟩
    rw [show i + (j + ctx - i) - ctx = j by omega, hq]
    exact h1

/-- `hunkS`, each line looking only at the lines around it. -/
def hunkF (ctx : Nat) (ls : List (Nat × LineKind)) : List (Nat × LineKind) :=
  let a := ls.toArray
  (ls.zipIdx.filter fun q => nearF ctx a q.2).map (·.1)

theorem hunkF_eq : @hunkF = @hunkS := by
  funext ctx ls
  unfold hunkF hunkS
  simp only [nearF_eq]

def hunkRowsF (ctx : Nat) (r : DiffL) : DiffL := r.map fun x => (x.1, hunkF ctx x.2)

theorem hunkRowsF_eq : @hunkRowsF = @hunkRows := by
  funext ctx r
  unfold hunkRowsF hunkRows
  rw [hunkF_eq]

/-! ## The answer with each change's rows transformed -/

/-- **The site answer with each landed change's diff rows passed through `h`**: with `h = id` it
is `siteJT` (`siteJTH_id`); with `hunkRows ctx`, each file's diff as hunks. -/
def siteJTH (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  siteJR st fl fun c => h (diffRowsP (storeOfT st) c)

theorem siteJTH_id (st : FState) (fl : Option (List (ChangeId × List Flag))) : siteJTH id st fl = siteJT st fl :=
  siteJR_eq st fl

/-- `siteIncWF`, the answer's rows through `h` (the cache keeps them whole). -/
def siteIncWG (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) (g : Change R → DiffL) :
    J × List (ChangeId × DiffL) :=
  let L := ((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map fun c => (c.id, g c)
  let RM := cacheMap L
  (siteJRF st fl fun c => h ((RM[c.id]?).getD []), L)

theorem siteIncWG_eq (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) (g : Change R → DiffL)
    (hN : ((storeOfT st).map (·.id)).Nodup)
    (hg : ∀ c ∈ storeOfT st, g c = diffRowsP (storeOfT st) c) :
    siteIncWG h st fl g = (siteJTH h st fl, cacheOf (storeOfT st) (mainOf st)) := by
  have hL : ((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map (fun c => (c.id, g c)) =
      cacheOf (storeOfT st) (mainOf st) := by
    unfold cacheOf
    apply List.map_congr_left
    intro c hc
    rw [hg c (List.mem_filter.1 hc).1]
  have hNf : (((storeOfT st).filter fun c => decide (c.id ∈ mainOf st)).map (·.id)).Nodup :=
    hN.sublist ((List.filter_sublist).map _)
  unfold siteIncWG siteJTH
  rw [siteJRF_eq]
  simp only [hL]
  congr 1
  apply siteJR_congr
  intro c hc hm
  rw [cacheMap_get, cacheOf, lookup_rows, find_id_nodup (List.mem_filter.2 ⟨hc, decide_eq_true hm⟩) hNf]
  rfl

/-- `siteIncFF`, the answer's rows through `h`. -/
def siteIncFG (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL) :
    J × List (ChangeId × DiffL) :=
  let S := storeOfT st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let SG := S.map fun d => (d, groupF d)
  let M := mainOf st
  let todo := M.filter fun i => !C.contains i
  let D := placeMapT es adj fuel (opsMap SG) todo (buckets S)
  siteIncWG h st fl (rowsF C D es adj fuel SG)

theorem siteIncFG_eq (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) (C : Std.HashMap ChangeId DiffL)
    (hN : ((storeOfT st).map (·.id)).Nodup)
    (hC : ∀ c ∈ storeOfT st, ∀ d, C[c.id]? = some d → d = diffRowsP (storeOfT st) c) :
    siteIncFG h st fl C = (siteJTH h st fl, cacheOf (storeOfT st) (mainOf st)) := by
  unfold siteIncFG
  rw [placeMapT_eq, placeMapD_eq, placeMapB_eq]
  apply siteIncWG_eq h st fl _ hN
  intro c hc
  unfold rowsF
  cases hh : C[c.id]? with
  | some d => exact hC c hc d hh
  | none => exact diffRowsF_eq hN _ hc

/-- `siteIncJFF`, the answer's rows through `h`. -/
def siteIncJFG (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J) : J :=
  let S := storeOfT st
  let ids := S.map (·.id)
  if nodupGo {} ids then
    let r := siteIncFG h st fl (cacheIn S prev)
    .obj [("site", r.1), ("cache", cacheJ S.length ids r.2)]
  else .obj [("site", siteJTH h st fl), ("cache", .null)]

/-- `siteIncSpec`, the answer's rows through `h`. -/
def siteIncSpecG (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  let S := storeOfT st
  let ids := S.map (·.id)
  if nodupGo {} ids then .obj [("site", siteJTH h st fl), ("cache", cacheJ S.length ids (cacheOf S (mainOf st)))]
  else .obj [("site", siteJTH h st fl), ("cache", .null)]

theorem siteIncJFG_eq (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) (prev : Option J)
    (hprev : ∀ n ids0 l, prev.bind cacheOfJ = some (n, ids0, l) →
      ∃ M0, l = cacheOf ((storeOfT st).take n) M0) :
    siteIncJFG h st fl prev = siteIncSpecG h st fl := by
  unfold siteIncJFG siteIncSpecG
  dsimp only
  split
  · rename_i hn
    have hN := (nodupGo_ok _ _ hn).1
    have : siteIncFG h st fl (cacheIn (storeOfT st) prev) =
        (siteJTH h st fl, cacheOf (storeOfT st) (mainOf st)) := by
      apply siteIncFG_eq h st fl _ hN
      intro c hc d hd
      unfold cacheIn at hd
      split at hd
      · rename_i n ids0 l hp
        split at hd
        · rename_i hck
          simp only [Bool.and_eq_true] at hck
          obtain ⟨M0, rfl⟩ := hprev n ids0 l hp
          unfold checkB at hck
          simp only [Bool.and_eq_true] at hck
          have hF := freshB_ok hck.2.1
          have hS := List.take_append_drop n (storeOfT st)
          have hc' : c ∈ (storeOfT st).take n ++ (storeOfT st).drop n := by rw [hS]; exact hc
          have hN' : (((storeOfT st).take n ++ (storeOfT st).drop n).map (·.id)).Nodup := by rw [hS]; exact hN
          have := cache_ok M0 hF hN' hc' hd
          rw [hS] at this
          exact this
        · simp at hd
      · simp at hd
    simp only [this]
  · rfl

/-- `siteJPF`, the answer's rows through `h` (`siteJPG_eq`). -/
def siteJPG (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  if nodupGo {} ((storeOfT st).map (·.id)) then (siteIncFG h st fl {}).1 else siteJTH h st fl

theorem siteJPG_eq (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) :
    siteJPG h st fl = siteJTH h st fl := by
  unfold siteJPG
  split
  · rename_i hn
    rw [siteIncFG_eq h st fl {} (nodupGo_ok _ _ hn).1 (fun c _ d hd => by simp at hd)]
  · rfl

/-- `mochi forge site`'s answer as a string, the rows through `h`. -/
def siteTextG (h : DiffL → DiffL) (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineSF (siteJPG h st (flagsK noFlags log st kept))), [])

/-- **`mochi forge site` answers `siteJTH h`** (the flags as before), written as `lineS`. -/
theorem siteTextG_eq (h : DiffL → DiffL) (noFlags : Bool) (kept : Option String) (ck log : Bytes) (objs : Option Bytes) :
    siteTextG h noFlags kept ck log objs = match loadC ck log objs with
      | .needObjects => (none, [.needObjects])
      | .err e => (none, [.act (.err (e ++ "\n"))])
      | .ok st _ _ => (some (lineS (siteJTH h st (flagsK noFlags log st kept))), []) := by
  unfold siteTextG
  split <;> simp only [siteJPG_eq, lineSF_eq]

/-- `mochi forge site-inc`'s answer as a string, the rows through `h`. -/
def siteIncTextG (h : DiffL → DiffL) (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) : Option String × List CAct :=
  match loadC ck log objs with
  | .needObjects => (none, [.needObjects])
  | .err e => (none, [.act (.err (e ++ "\n"))])
  | .ok st _ _ => (some (lineSF (siteIncJFG h st (flagsK noFlags log st kept) prev)), [])

/-- **`mochi forge site-inc` answers `siteIncJFG h`**, which is `siteIncSpecG h` (`siteIncJFG_eq`). -/
theorem siteIncTextG_eq (h : DiffL → DiffL) (noFlags : Bool) (kept : Option String) (prev : Option J) (ck log : Bytes)
    (objs : Option Bytes) :
    siteIncTextG h noFlags kept prev ck log objs = match loadC ck log objs with
      | .needObjects => (none, [.needObjects])
      | .err e => (none, [.act (.err (e ++ "\n"))])
      | .ok st _ _ => (some (lineS (siteIncJFG h st (flagsK noFlags log st kept) prev)), []) := by
  unfold siteIncTextG
  split <;> simp only [lineSF_eq]

end Mochi.Forge.Site
