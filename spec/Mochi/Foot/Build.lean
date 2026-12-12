import Mochi.Foot.Iface
import Mochi.Impl.Fast.Proof.CliIOF

/-!
# C27-S4-P3: reconstructing the footprint's change caches

The loaded state's bookkeeping is reconstructed from compact objects, without
replaying or retaining the store. The object-inventory issue in the original
builder contract is recorded separately in `BuildAudit`.
-/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- The compact object's tree ids. -/
def treeIdsOf (o : CObj) : List Nat := (atKey o.edits []).map (·.id)

/-- The compact object's line ids, in the loader's order. -/
def lineOpsOf (o : CObj) : List (Path × List Nat) :=
  (keysOf o).map fun p => (p, (lopsOf o p).map (·.1))

/-- Exact optional cache shapes, including missing change ids. -/
structure CacheShape (st : FState) : Prop where
  treeIds : ∀ i : ChangeId, st.treeIds[i]? = st.changes[i]?.map treeIdsOf
  lineOps : ∀ i : ChangeId, st.lineOps[i]? = st.changes[i]?.map lineOpsOf
  treeOps : ∀ i : ChangeId, st.treeOps[i]?.isSome = st.changes[i]?.isSome

theorem cacheShape_empty (os : FObjs) :
    CacheShape { (default : FState) with objs := os } := by
  constructor
  · intro i
    change (∅ : Std.HashMap Nat (List Nat))[i]? = (∅ : Std.HashMap Nat CObj)[i]?.map _
    simp
  · intro i
    change (∅ : Std.HashMap Nat (List (Path × List Nat)))[i]? = (∅ : Std.HashMap Nat CObj)[i]?.map _
    simp
  · intro i
    change (∅ : Std.HashMap Nat (Array Tree.Op))[i]?.isSome = (∅ : Std.HashMap Nat CObj)[i]?.isSome
    simp

theorem CacheShape.submit {st st' : FState} (h : CacheShape st) {o : CObj}
    (hs : st.submit o = some st') : CacheShape st' := by
  have f := submit_facts hs
  constructor
  · intro i
    rw [f.treeIds, f.changes]
    simp only [Std.HashMap.getElem?_insert]
    split
    · rfl
    · exact h.treeIds i
  · intro i
    rw [f.lineOps, f.changes]
    simp only [Std.HashMap.getElem?_insert]
    split
    · rfl
    · exact h.lineOps i
  · intro i
    rw [f.treeOps, f.changes]
    simp only [Std.HashMap.getElem?_insert]
    split
    · rfl
    · exact h.treeOps i

theorem CacheShape.land {st st' : FState} (h : CacheShape st) {i : ChangeId}
    (hs : st.land i = some st') : CacheShape st' := by
  obtain ⟨_, _, _, _, rfl⟩ := FState.land_facts hs
  exact ⟨h.treeIds, h.lineOps, h.treeOps⟩

theorem CacheShape.replay {st st' : FState} (h : CacheShape st) {r : Record Cli.Hash}
    (hr : FState.replay st r = .ok st') : CacheShape st' := by
  cases r with
  | submit hh =>
    unfold FState.replay at hr
    cases hg : FObjs.getObj cobjC st.objs hh with
    | none => simp [hg] at hr
    | some o =>
      simp only [hg] at hr
      cases hs : st.submit o with
      | none => simp [hs] at hr
      | some s => simp only [hs] at hr; cases hr
                  have h1 := h.submit hs
                  exact ⟨h1.treeIds, h1.lineOps, h1.treeOps⟩
  | land i =>
    unfold FState.replay at hr
    cases hs : st.land i with
    | none => simp [hs] at hr
    | some s => simp only [hs] at hr; cases hr
                have h1 := h.land hs
                exact ⟨h1.treeIds, h1.lineOps, h1.treeOps⟩

theorem CacheShape.replays : ∀ (rs : List (Record Cli.Hash)) {st st' : FState},
    CacheShape st → rs.foldlM FState.replay st = .ok st' → CacheShape st'
  | [], _, _, h, hr => by cases hr; exact h
  | r :: rs, st, st', h, hr => by
    simp only [List.foldlM_cons] at hr
    cases hs : FState.replay st r with
    | error e => rw [hs] at hr; cases hr
    | ok s => rw [hs] at hr; exact CacheShape.replays rs (h.replay hs) hr

/-- Loaded cache entries have exactly the shape of the compact object. -/
theorem load_cacheShape {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) : CacheShape st := by
  rw [loadB_eq] at hl
  obtain ⟨os, rs, _, _, _, hr⟩ := load_ok hl
  exact CacheShape.replays rs (cacheShape_empty os) hr

/-- Tree id lookup, without the loaded cache. -/
def treeIdsRd (R : Rd) (i : ChangeId) : Option (List Nat) :=
  (R.obj i).map treeIdsOf

/-- Line id lookup, without the loaded cache. -/
def lineOpsRd (R : Rd) (i : ChangeId) : Option (List (Path × List Nat)) :=
  (R.obj i).map lineOpsOf

/-- Expanded tree operations, using the change's ancestor read. -/
def treeOpsRd (R : Rd) (i : ChangeId) : Option (Array Tree.Op) :=
  (R.obj i).map fun o =>
    (treeExp (sortIds (((R.anc i).getD {}).toList.flatMap fun a =>
      (treeIdsRd R a).getD [])) (atKey o.edits [])).toArray

/-- As in `submit`, changes without tree edits do not scan ancestor tree ids. -/
def treeOpsRdLazy (R : Rd) (i : ChangeId) : Option (Array Tree.Op) :=
  (R.obj i).map fun o =>
    if o.edits.any (fun e => match e with | .tree .. => true | .line .. => false) then
      (treeExp (sortIds (((R.anc i).getD {}).toList.flatMap fun a =>
        (treeIdsRd R a).getD [])) (atKey o.edits [])).toArray
    else #[]

@[csimp] theorem treeOpsRd_eq_lazy : @treeOpsRd = @treeOpsRdLazy := by
  funext R i
  unfold treeOpsRd treeOpsRdLazy
  cases R.obj i with
  | none => rfl
  | some o =>
    simp only [Option.map_some, Option.some.injEq]
    split
    · rfl
    · next h =>
      rw [atKey_nil_of_noTree (o := o) (Bool.eq_false_iff.2 h)]
      rfl

theorem treeIdsRd_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) {R : Rd} (hR : R.Agrees st) (i : ChangeId) :
    treeIdsRd R i = st.treeIds[i]? := by
  rw [(load_cacheShape hl).treeIds i]
  simp only [treeIdsRd, hR.obj]

theorem lineOpsRd_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) {R : Rd} (hR : R.Agrees st) (i : ChangeId) :
    lineOpsRd R i = st.lineOps[i]? := by
  rw [(load_cacheShape hl).lineOps i]
  simp only [lineOpsRd, hR.obj]

theorem treeOpsRd_eq {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (hi : st.Inv) {R : Rd} (hR : R.Agrees st)
    (i : ChangeId) : treeOpsRd R i = st.treeOps[i]? := by
  have hc := load_cacheShape hl
  unfold treeOpsRd
  rw [hR.obj i]
  cases ho : st.changes[i]? with
  | none =>
    have h := hc.treeOps i
    rw [ho] at h
    cases ht : st.treeOps[i]? with
    | none => rfl
    | some a => simp [ht] at h
  | some o =>
    have h := hc.treeOps i
    rw [ho] at h
    cases ht : st.treeOps[i]? with
    | none => simp [ht] at h
    | some a =>
      simp only [Option.map_some, Option.some.injEq]
      have hb : sortIds (((R.anc i).getD {}).toList.flatMap fun a =>
          (treeIdsRd R a).getD []) = st.base i [] := by
        simp only [hR.anc, treeIdsRd_eq hl hR, FState.base,
          Std.HashMap.getD_eq_getD_getElem?]
      rw [hb]
      have he := hi.treeOps i o ho
      rw [Std.HashMap.getD_eq_getD_getElem?, ht] at he
      simp only [Option.getD_some] at he
      exact (congrArg List.toArray he).symm.trans (by simp)

/-- The line operations at the requested keys, found through their writers. -/
def keyOpIds (R : Rd) (keys : List Path) : List Nat :=
  keys.flatMap fun p => (R.writers p).flatMap fun i =>
    ((lineOpsRd R i).getD []).flatMap fun (q, ids) => if q == p then ids else []

/-- The changes whose complete ancestor sets this footprint needs. -/
def ancIds (R : Rd) (N : Need) : List Nat :=
  let ids := keyOpIds R N.keys
  N.changes ++ ids ++ (ids.filterMap R.op).map (·.chg)

/-- A key map containing just the requested keys. -/
def keyMap (f : Path → FRC) (keys : List Path) : PMapF :=
  keys.foldl (fun m p => m.insert p (f p)) {}

theorem keyMap_get (f : Path → FRC) (p : Path) : ∀ (keys : List Path) (m : PMapF),
    (keys.foldl (fun m q => m.insert q (f q)) m).get p =
      if p ∈ keys then f p else m.get p
  | [], m => by simp
  | q :: keys, m => by
    rw [List.foldl_cons, keyMap_get f p keys]
    unfold PMapF.get
    rw [Std.HashMap.getD_insert]
    by_cases hp : p ∈ keys
    · simp [hp]
    · by_cases h : q = p
      · subst h; simp
      · simp [h, hp, Ne.symm h]

/-- Snapshots outside main are empty, as required by the store invariant. -/
def snapRdAt (R : Rd) (i : ChangeId) (p : Path) : FRC :=
  if R.main.contains i then R.snap i p else FRC.empty p

/-- Text ids mentioned by the requested changes. Values are read via `R.text`,
so an old change cannot reintroduce a text overwritten by a later submission. -/
def textIds (R : Rd) (N : Need) : List Nat :=
  N.changes.flatMap fun i => ((R.obj i).toList.flatMap (·.texts)).map (·.1)

/-- The finite inventory missing from `Rd`: every stored hash, including
unreferenced objects. Bytes are unnecessary for `FootOK2.objs`. -/
def HashInventory (R : Rd) (hashes : List Cli.Hash) : Prop :=
  ∀ h, R.hasObj h = hashes.contains h

/-- A builder with an explicit complete hash inventory. The original
`BuildSound2` input does not expose this inventory (see `BuildAudit`). -/
def buildWithInventory (hashes : List Cli.Hash) (R : Rd) (N : Need) : FState where
  main := R.main
  mainSet := Std.HashSet.ofList R.main.toList
  storeOrder := R.storeOrder
  nextId := R.nextId
  nextChange := R.nextChange
  headIs := R.headIs
  log := R.log
  objs := ⟨hashes.map fun h => (h, ByteArray.empty)⟩
  changes := KeyEnv.buildMap R.obj N.changes
  treeOps := KeyEnv.buildMap (treeOpsRd R) N.changes
  treeIds := KeyEnv.buildMap (treeIdsRd R) N.changes
  lineOps := KeyEnv.buildMap (lineOpsRd R) N.changes
  snaps := KeyEnv.buildMap (fun i => some (keyMap (snapRdAt R i) N.keys)) N.changes
  head := keyMap R.head N.keys
  env := ⟨KeyEnv.buildMap R.op (keyOpIds R N.keys), KeyEnv.buildMap R.anc (ancIds R N)⟩
  texts := KeyEnv.buildMap R.text (textIds R N)

theorem inventory_lookup (hashes : List Cli.Hash) (h : Cli.Hash) :
    ((hashes.map fun h => (h, ByteArray.empty)).lookup h).isSome = hashes.contains h := by
  induction hashes with
  | nil => rfl
  | cons a hashes ih =>
    by_cases ha : h = a
    · subst ha; simp
    · have hb : (h == a) = false := beq_eq_false_iff_ne.2 ha
      simp [List.lookup, hb, ha, ih]

theorem keysOf_writes {o : CObj} {p : Path} (hp : p ∈ keysOf o) :
    p ∈ (Mochi.Forge.Thin.expandT o).writes := by
  have hw : (Mochi.Forge.Thin.expandT o).writes = o.edits.map CEdit.key := by
    simp only [Mochi.Forge.Thin.expandT, Change.writes, List.map_map]
    congr 1
    funext e
    cases e <;> rfl
  rw [hw]
  unfold keysOf at hp
  rw [List.mem_eraseDups] at hp
  obtain ⟨e, he, h⟩ := List.mem_filterMap.1 hp
  cases e with
  | tree i r => cases h
  | line k ks i r =>
    cases h
    exact List.mem_map.2 ⟨_, he, rfl⟩

theorem lineOps_writer {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (hi : st.Inv) {R : Rd} (hR : R.Agrees st)
    {i : ChangeId} {p : Path} {ids : List Nat} (hp : (p, ids) ∈ st.lineOps.getD i []) :
    i ∈ R.writers p := by
  have hs := (load_cacheShape hl).lineOps i
  rw [Std.HashMap.getD_eq_getD_getElem?, hs] at hp
  cases ho : st.changes[i]? with
  | none => simp [ho] at hp
  | some o =>
    simp only [ho, Option.map_some, Option.getD_some] at hp
    obtain ⟨q, hq, he⟩ := List.mem_map.1 hp
    have hqp : q = p := congrArg Prod.fst he
    subst q
    rw [hR.writers p, writersIx, ← Array.foldr_toList, writers_outer]
    exact ⟨i, hi.mem_storeOrder ho, o, ho, rfl, keysOf_writes hq⟩

theorem opAt_mem {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (hi : st.Inv) {R : Rd} (hR : R.Agrees st)
    {keys : List Path} {x : Nat} (hx : OpAt st keys x) : x ∈ keyOpIds R keys := by
  obtain ⟨i, p, ids, hp, hlop, hx⟩ := hx
  apply List.mem_flatMap.2
  refine ⟨p, hp, List.mem_flatMap.2 ⟨i, lineOps_writer hl hi hR hlop, ?_⟩⟩
  apply List.mem_flatMap.2
  refine ⟨(p, ids), ?_, ?_⟩
  · simpa only [lineOpsRd_eq hl hR, ← Std.HashMap.getD_eq_getD_getElem?] using hlop
  · simpa using hx

theorem snapRdAt_eq {st : FState} (hi : st.Inv) {R : Rd} (hR : R.Agrees st)
    (i : ChangeId) (p : Path) : snapRdAt R i p = st.snapAt i p := by
  unfold snapRdAt
  by_cases hm : i ∈ st.main.toList
  · have hc : R.main.contains i = true := by
      rw [hR.main]; simpa using hm
    rw [ite_eq_left hc]
    exact hR.snap i hm p
  · have hc : R.main.contains i = false := by
      rw [hR.main]; simpa using hm
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hs : st.snaps.contains i = false := by
      cases he : st.snaps.contains i with
      | false => rfl
      | true => exact (hm (hi.snapKeys i he)).elim
    exact (FState.snapAt_none hs p).symm

theorem buildMap_sub {β : Type} (f : Nat → Option β) (ids : List Nat)
    (i : Nat) (v : β) (h : (KeyEnv.buildMap f ids)[i]? = some v) : f i = some v := by
  have hs := KeyEnv.buildMap_inv f ids {} (fun _ => .inl (by simp)) i
  rcases hs with hs | hs
  · change (KeyEnv.buildMap f ids)[i]? = none at hs
    rw [h] at hs; cases hs
  · exact hs.symm.trans h

/-- With the missing inventory made explicit, every field of `FootOK2` holds.
Only `treeOpsRd_eq` and writer coverage need the loaded-state hypotheses. -/
theorem buildWithInventory_ok {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (hi : st.Inv)
    (R : Rd) (hR : R.Agrees st) (N : Need) (hashes : List Cli.Hash)
    (hH : HashInventory R hashes) : FootOK2 (buildWithInventory hashes R N) st N := by
  have hops (x : Nat) (hx : OpAt st N.keys x) :
      (buildWithInventory hashes R N).env.ops[x]? = st.env.ops[x]? := by
    exact (KeyEnv.buildMap_mem R.op (opAt_mem hl hi hR hx)).trans (hR.op x)
  have hanc (x : Nat) (hx : x ∈ ancIds R N) :
      (buildWithInventory hashes R N).env.anc[x]? = st.env.anc[x]? := by
    exact (KeyEnv.buildMap_mem R.anc hx).trans (hR.anc x)
  have chg_mem (x : Nat) (hx : OpAt st N.keys x) (o : COp)
      (ho : (buildWithInventory hashes R N).env.ops[x]? = some o) : o.chg ∈ ancIds R N := by
    have hread : R.op x = some o := by rw [hR.op x, ← hops x hx]; exact ho
    apply List.mem_append_right (N.changes ++ keyOpIds R N.keys)
    exact List.mem_map.2 ⟨o, List.mem_filterMap.2 ⟨x, opAt_mem hl hi hR hx, hread⟩, rfl⟩
  refine {
    main := hR.main
    mainSet := ?_
    storeOrder := hR.storeOrder
    nextId := hR.nextId
    nextChange := hR.nextChange
    headIs := hR.headIs
    log := hR.log
    objs := ?_
    changes := ?_
    treeOps := ?_
    treeIds := ?_
    lineOps := ?_
    changesSub := ?_
    snaps := ?_
    head := ?_
    env := ?_
    anc := ?_
    texts := ?_
    textsSub := ?_
    ancC := ?_ }
  · intro i
    change (Std.HashSet.ofList R.main.toList).contains i = _
    rw [Std.HashSet.contains_ofList, hR.main]
    cases hc : st.mainSet.contains i with
    | false =>
      apply Bool.eq_false_iff.2
      intro hm
      have he := (hi.mainSet i).2 (List.contains_iff_mem.1 hm)
      rw [hc] at he
      cases he
    | true => exact List.contains_iff_mem.2 ((hi.mainSet i).1 hc)
  · intro h
    exact (inventory_lookup hashes h).trans ((hH h).symm.trans (hR.hasObj h))
  · intro i hi
    exact (KeyEnv.buildMap_mem R.obj hi).trans (hR.obj i)
  · intro i hiN
    exact (KeyEnv.buildMap_mem (treeOpsRd R) hiN).trans (treeOpsRd_eq hl hi hR i)
  · intro i hiN
    exact (KeyEnv.buildMap_mem (treeIdsRd R) hiN).trans (treeIdsRd_eq hl hR i)
  · intro i hiN
    exact (KeyEnv.buildMap_mem (lineOpsRd R) hiN).trans (lineOpsRd_eq hl hR i)
  · intro i c hc
    rw [← hR.obj i]
    exact buildMap_sub R.obj N.changes i c hc
  · intro i hiN p hp
    change ((KeyEnv.buildMap (fun i => some (keyMap (snapRdAt R i) N.keys)) N.changes).getD i {}).get p = _
    rw [Std.HashMap.getD_eq_getD_getElem?, KeyEnv.buildMap_mem _ hiN]
    simp only [Option.getD_some, keyMap, keyMap_get, ite_eq_left hp]
    exact snapRdAt_eq hi hR i p
  · intro p hp
    change (keyMap R.head N.keys).get p = _
    simp only [keyMap, keyMap_get, ite_eq_left hp]
    exact hR.head p
  · refine ⟨hops, ?_, ?_⟩
    · intro i o hiP ho
      have he := hi.envWF i o ((hops i hiP).symm.trans ho)
      exact he ▸ hiP
    · intro i j a b hiP hjP ha hb
      unfold Env.hb
      have he := hanc b.chg (chg_mem j hjP b hb)
      rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getD_eq_getD_getElem?, he]
  · intro x hx
    apply hanc x
    exact List.mem_append_left _ (List.mem_append_right _ (opAt_mem hl hi hR hx))
  · intro i hiN o ho t ht
    apply Eq.trans (KeyEnv.buildMap_mem R.text ?_) (hR.text t)
    apply List.mem_flatMap.2
    refine ⟨i, hiN, ?_⟩
    simpa [hR.obj i, ho] using ht
  · intro t b hb
    rw [← hR.text t]
    exact buildMap_sub R.text (textIds R N) t b hb
  · intro i hiN
    apply hanc i
    exact List.mem_append_left _ (List.mem_append_left _ hiN)

/-- Additive proposed read interface: the existing `Rd` plus the finite object
hash inventory. Existing `Rd`, `FootOK2`, and `BuildSound2` stay unchanged. -/
structure BuildRd extends Rd where
  objHashes : List Cli.Hash

structure BuildRd.Agrees (R : BuildRd) (st : FState) : Prop extends R.toRd.Agrees st where
  objHashes : ∀ h, R.objHashes.contains h = (st.objs.objs.lookup h).isSome

/-- The footprint builder over the proposed inventory-bearing reads. -/
def build (R : BuildRd) (N : Need) : FState :=
  buildWithInventory R.objHashes R.toRd N

/-- The new entry point is exactly the inventory-parameterized builder. -/
theorem build_eq (R : BuildRd) (N : Need) :
    build R N = buildWithInventory R.objHashes R.toRd N := rfl

/-- Every footprint field, from agreement of the inventory-bearing reads.
This uses `BuildRd.Agrees`; it deliberately does not claim `BuildSound2`. -/
theorem build_ok {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (hi : st.Inv)
    (R : BuildRd) (hR : R.Agrees st) (N : Need) : FootOK2 (build R N) st N := by
  apply buildWithInventory_ok hl hi R.toRd hR.toAgrees N R.objHashes
  intro h
  exact (hR.toAgrees.hasObj h).trans (hR.objHashes h).symm


/-! ## The original bare-read contract

`hasObj` is logically sufficient: stored hashes are 32 bytes, so exhaustive
membership queries recover the inventory. This settles `BuildSound2` without
extra assumptions or noncomputable choice. Its 2^256 candidates make this a
specification witness, not the daemon implementation; `build` above takes the
explicit inventory to avoid that enumeration.
-/

/-- Every byte string of a given length. Used only by the bare-read witness. -/
def byteStrings : Nat → List Bytes
  | 0 => [[]]
  | n + 1 => (List.range 256).flatMap fun b =>
      (byteStrings n).map (UInt8.ofNat b :: ·)

theorem mem_byteStrings (n : Nat) (h : Bytes) :
    h ∈ byteStrings n ↔ h.length = n := by
  induction n generalizing h with
  | zero => simp [byteStrings]
  | succ n ih =>
    cases h with
    | nil => simp [byteStrings]
    | cons b bs =>
      constructor
      · intro hm
        obtain ⟨v, _, he⟩ := List.mem_flatMap.1 hm
        obtain ⟨t, ht, he⟩ := List.mem_map.1 he
        cases he
        simp only [List.length_cons]
        exact congrArg Nat.succ ((ih bs).1 ht)
      · intro hn
        have ht : bs.length = n := Nat.succ.inj hn
        apply List.mem_flatMap.2
        refine ⟨b.toNat, List.mem_range.2 (UInt8.toNat_lt b), ?_⟩
        apply List.mem_map.2
        exact ⟨bs, (ih bs).2 ht, by rw [UInt8.ofNat_toNat]⟩

theorem objHash_length32 (b : Bytes) : (objHash b).length = 32 := by
  unfold objHash Hash.Sha256.Digest.toList
  rw [Array.length_toList]
  exact (Hash.Sha256.sha256 b.toByteArray).size_eq

/-- Loading object frames only introduces SHA-256 keys, including orphan frames. -/
def HashWidth32 (s : FObjs) : Prop := ∀ p ∈ s.objs, p.1.length = 32

theorem hashWidth32_cons {s : FObjs} (hs : HashWidth32 s) {h : Cli.Hash} {b : ByteArray}
    (hh : h.length = 32) : HashWidth32 ⟨(h, b) :: s.objs⟩ := by
  intro p hp
  rcases List.mem_cons.1 hp with hp | hp
  · cases hp; exact hh
  · exact hs p hp

theorem hashWidth32_put {s t : FObjs} (hs : HashWidth32 s) {b : Bytes} {h : Cli.Hash}
    (hp : s.put b = some (h, t)) : HashWidth32 t := by
  unfold FObjs.put at hp
  split at hp
  · split at hp
    · have ht : s = t := congrArg Prod.snd (Option.some.inj hp)
      rw [← ht]
      exact hs
    · cases hp
  · have ht : (⟨(objHash b, b.toByteArray) :: s.objs⟩ : FObjs) = t :=
      congrArg Prod.snd (Option.some.inj hp)
    exact ht ▸ hashWidth32_cons hs (objHash_length32 b)

theorem hashWidth32_fold : ∀ (bs : List Bytes) {s t : FObjs}, HashWidth32 s →
    bs.foldlM FObjs.putF s = some t → HashWidth32 t
  | [], s, t, hs, h => by cases h; exact hs
  | b :: bs, s, t, hs, h => by
    simp only [List.foldlM_cons, bind, Option.bind] at h
    unfold FObjs.putF at h
    cases hp : s.put b with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Option.map_some] at h
      exact hashWidth32_fold bs (hashWidth32_put hs hp) h

theorem load_hashWidth32 {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) : HashWidth32 st.objs := by
  rw [loadB_eq] at hl
  obtain ⟨ps, _, _, hp, _, _⟩ := FState.load_ok hl
  exact hashWidth32_fold ps (by intro p hp; cases hp) hp

theorem lookup_hashWidth32 {s : FObjs} (hs : HashWidth32 s) {h : Cli.Hash}
    (hh : (s.objs.lookup h).isSome = true) : h.length = 32 := by
  cases he : s.objs.lookup h with
  | none => simp [he] at hh
  | some b =>
    obtain ⟨l₁, l₂, hl, _⟩ := List.lookup_eq_some_iff.1 he
    apply hs (h, b)
    rw [hl]
    simp

/-- A complete inventory from bare reads, by exhaustive 256-bit membership queries. -/
def exhaustiveHashes (R : Rd) : List Cli.Hash :=
  (byteStrings 32).filter R.hasObj

theorem exhaustiveHashes_ok {ob lb : ByteArray} {st : FState}
    (hl : FState.loadB ob lb = .ok st) (R : Rd) (hR : R.Agrees st) :
    HashInventory R (exhaustiveHashes R) := by
  intro h
  apply Bool.eq_iff_iff.2
  rw [List.contains_iff_mem]
  constructor
  · intro hh
    apply List.mem_filter.2
    refine ⟨(mem_byteStrings 32 h).2 ?_, hh⟩
    exact lookup_hashWidth32 (load_hashWidth32 hl) ((hR.hasObj h).symm ▸ hh)
  · intro hh
    exact (List.mem_filter.1 hh).2

/-- Executable witness for the unchanged bare-`Rd` contract. Exponential search
is intentional here; use `build` with a mapped hash inventory in the daemon. -/
def buildBare (R : Rd) (N : Need) : FState :=
  buildWithInventory (exhaustiveHashes R) R N

/-- Equality to the already proved inventory builder; no footprint field is weakened. -/
theorem buildBare_eq (R : Rd) (N : Need) :
    buildBare R N = buildWithInventory (exhaustiveHashes R) R N := rfl

/-- The original `BuildSound2`, over bare reads and exactly its original hypotheses. -/
theorem buildBare_sound : BuildSound2 buildBare := by
  intro ob lb st hl hi R hR N
  exact buildWithInventory_ok hl hi R hR N _ (exhaustiveHashes_ok hl R hR)

end Mochi.Foot
