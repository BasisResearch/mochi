import Mochi.Facts.Repo
import Mochi.Impl.Agent.Decls

/-!
# C14 P5 with the elaborated provider

`docs/proof-plan-c14.md` asks for declaration-level read sets "against
declaration ids, elaborated statement hashes and deps", which is exactly what
C17 reports. With the text provider a declaration is a set of line atoms
(`Agent/Decls.lean`); with the elaborator it is a *name*, so the footprint
registry is keyed by name and the facts decide what changed:

* `declWrites before after`: the declarations whose fact differs between the
  facts of `main` just before a landing and just after it — the statement
  hash, and the value hash where unfolding matters (`iface`). A theorem whose
  proof changed is not a write (`thm_proof_not_write`), which is the point of
  C14's interface. `declWritesIx` is the index form a landing runs, proved
  equal by `declWritesIx_eq`.
* `declReads G ws`: the declarations a change reads: the ones it writes and
  everything they use (`Graph.uses`, specified by `mem_uses`).
* `declFp`: the change as a footprint change over `Agent.fpReg`, the registry
  of one trivially clean kind, keyed by declaration name instead of line
  atom. The indexed landing engine runs on it unchanged.
* `FactStale`: a landed change the change did not see wrote a declaration it
  reads. `factStale_iff` proves the footprint's `Stale` is exactly that, and
  `declFlagsE_ok` that the flags the engine records are `FlagsOK` for the
  footprint repository, so `Flag.stale` is recorded exactly when the landing
  is declaration-stale.
-/

namespace Mochi.Facts

open Mochi.Impl Mochi.Impl.Agent

/-! Everything below is over Mochi's own repository registry (`Impl.R`), as
`Agent/Decls.lean` is. -/

/-- The footprint path of a declaration. -/
def declKey (n : String) : Path := ["d", n]

theorem declKey_inj {n m : String} (h : declKey n = declKey m) : n = m :=
  (List.cons.inj (List.cons.inj h).2).1

/-- The declarations among `ns` whose fact changed. -/
def declWritesIn (before after : Raw) (ns : List String) : List String :=
  ns.filter fun n => ifaceAt before n != ifaceAt after n

/-- The declarations whose fact changed: a new name, a gone name, or a
different interface. -/
def declWrites (before after : Raw) : List String :=
  declWritesIn before after ((before.map (·.name) ++ after.map (·.name)).eraseDups)

/-- The same from two interface indexes, so a landing does not search both
reports once per name. -/
def declWritesIx (ixa ixb : Std.HashMap String (String × Option String)) (ns : List String) :
    List String := ns.filter fun n => ixa[n]? != ixb[n]?

theorem declWritesIx_eq (before after : Raw) (ns : List String) :
    declWritesIx (ifaceIx before) (ifaceIx after) ns = declWritesIn before after ns := by
  unfold declWritesIx declWritesIn
  simp only [ifaceIx_get]

/-- The declarations a change reads: the ones it writes, and what they use. -/
def declReads (G : Raw) (ws : List String) : List String :=
  (ws ++ ws.flatMap (Graph.of G).uses).eraseDups

/-- A change's footprint at declaration granularity. -/
def declFp (ws rs : List String) (c : Change R) : Change fpReg :=
  ⟨c.id, c.deps, ws.map fun n => (⟨declKey n, ()⟩ : Edit fpReg), rs.map declKey, c.info⟩

/-- The footprint of one change in a landing of `c`: it writes its own
declarations, and reads `rs` if it is `c` itself. -/
def declFpAt (W : Change R → List String) (c : Change R) (rs : List String) (d : Change R) :
    Change fpReg := declFp (W d) (if d.id = c.id then rs else []) d

/-- The footprint store: every change writes its declarations; only `c` reads. -/
def declStore (W : Change R → List String) (S : List (Change R)) (c : Change R)
    (rs : List String) : List (Change fpReg) := S.map (declFpAt W c rs)

/-- A landed change `c` did not see wrote a declaration `c` reads. -/
def FactStale (W : Change R → List String) (S : List (Change R)) (M : List ChangeId)
    (c : Change R) (rs : List String) : Prop :=
  ∃ c' ∈ (⟨S, M⟩ : Mochi.Repo R).landed, ¬ InPast S c.id c'.id ∧ c'.id ≠ c.id ∧
    ∃ n ∈ rs, n ∈ W c'

/-- The declaration-level flags of landing `c` on `M`, from the engine. -/
def declFlagsE (W : Change R → List String) (S : List (Change R)) (M : List ChangeId)
    (c : Change R) (rs : List String) : Except Err (List Flag) :=
  Generic.landFlags fpB (declStore W S c rs) M (declFp (W c) rs c)

theorem declFp_writes (ws rs : List String) (c : Change R) :
    (declFp ws rs c).writes = ws.map declKey := by
  simp [declFp, Change.writes, List.map_map, Function.comp_def]

theorem declFpAt_writes (W : Change R → List String) (c : Change R) (rs : List String)
    (d : Change R) : (declFpAt W c rs d).writes = (W d).map declKey :=
  declFp_writes _ _ _

/-- **The footprint's staleness is declaration-level staleness.** -/
theorem factStale_iff {W : Change R → List String} {S : List (Change R)} {M : List ChangeId}
    {c : Change R} {rs : List String} :
    Stale (⟨declStore W S c rs, M⟩ : Mochi.Repo fpReg) (declFp (W c) rs c) ↔
      FactStale W S M c rs := by
  have hid : ∀ d : Change R, (declFpAt W c rs d).id = d.id := fun _ => rfl
  have hdp : ∀ d : Change R, (declFpAt W c rs d).deps = d.deps := fun _ => rfl
  unfold Stale FactStale declStore
  constructor
  · rintro ⟨c', hc', hnp, hne, p, hp, hw⟩
    obtain ⟨hcs, hcm⟩ := Store.mem_landed.1 hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hcs
    refine ⟨d, Store.mem_landed.2 ⟨hd, hcm⟩, fun h => hnp ((inPast_fp hid hdp).2 h), hne, ?_⟩
    simp only [declFp, List.mem_map] at hp
    obtain ⟨n, hn, rfl⟩ := hp
    rw [declFpAt_writes, List.mem_map] at hw
    obtain ⟨m, hm, hmn⟩ := hw
    exact ⟨n, hn, declKey_inj hmn ▸ hm⟩
  · rintro ⟨d, hd, hnp, hne, n, hn, hw⟩
    obtain ⟨hds, hdm⟩ := Store.mem_landed.1 hd
    refine ⟨_, Store.mem_landed.2 ⟨List.mem_map_of_mem hds, hdm⟩,
      fun h => hnp ((inPast_fp hid hdp).1 h), hne, declKey n,
      by simp only [declFp, List.mem_map]; exact ⟨n, hn, rfl⟩, ?_⟩
    rw [declFpAt_writes]; exact List.mem_map_of_mem hw

/-- **The engine's declaration-level flags are the specification's**, with the
elaborated provider: `FlagsOK` for the footprint repository, and `stale` is
recorded exactly when a landed change the lander had not seen wrote a
declaration it reads. -/
theorem declFlagsE_ok {W : Change R → List String} {S : List (Change R)} {M : List ChangeId}
    {c : Change R} {rs : List String} {fs : List Flag} (hc : c ∈ S)
    (h : declFlagsE W S M c rs = .ok fs) :
    FlagsOK (⟨declStore W S c rs, M⟩ : Mochi.Repo fpReg) (declFp (W c) rs c) fs ∧
      (Flag.stale ∈ fs ↔ FactStale W S M c rs) := by
  have hcS : declFp (W c) rs c ∈ declStore W S c rs :=
    List.mem_map.2 ⟨c, hc, by simp only [declFpAt, ite_true]⟩
  have ok := Generic.landFlags_ok hcS h
  exact ⟨ok, ok.stale.trans factStale_iff⟩

/-! ## What the provider reports -/

theorem mem_declWritesIn {before after : Raw} {ns : List String} {n : String} :
    n ∈ declWritesIn before after ns ↔ n ∈ ns ∧ ifaceAt before n ≠ ifaceAt after n := by
  unfold declWritesIn
  simp only [List.mem_filter, bne_iff_ne, ne_eq]

theorem mem_declWrites {before after : Raw} {n : String} :
    n ∈ declWrites before after ↔
      (n ∈ before.map (·.name) ∨ n ∈ after.map (·.name)) ∧ ifaceAt before n ≠ ifaceAt after n := by
  unfold declWrites
  rw [mem_declWritesIn]
  simp only [List.mem_eraseDups, List.mem_append]

/-- A theorem whose statement is unchanged is not a write, however its proof
changed: its `iface` has no value hash. -/
theorem thm_proof_not_write {before after : Raw} {n : String} {h : String}
    (hb : ifaceAt before n = some (h, none)) (ha : ifaceAt after n = some (h, none)) :
    n ∉ declWrites before after := by
  intro hn
  exact (mem_declWrites.1 hn).2 (by rw [hb, ha])

theorem mem_declReads {G : Raw} {ws : List String} {n : String} :
    n ∈ declReads G ws ↔ n ∈ ws ∨ ∃ m ∈ ws, n ∈ (Graph.of G).uses m := by
  unfold declReads
  simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap]

/-- The read set, spelled out against the specification: a declaration the
change writes, or one such declaration mentions. -/
theorem mem_declReads_uses {G : Raw} (hk : Keyed G) {ws : List String} {n : String} :
    n ∈ declReads G ws ↔ n ∈ ws ∨ ∃ m ∈ ws, Uses G m n := by
  rw [mem_declReads]
  exact or_congr_right ⟨fun ⟨m, hm, h⟩ => ⟨m, hm, (mem_uses hk).1 h⟩,
    fun ⟨m, hm, h⟩ => ⟨m, hm, (mem_uses hk).2 h⟩⟩

end Mochi.Facts
