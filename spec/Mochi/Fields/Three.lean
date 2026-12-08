import Mochi.Fields.Main

/-!
# The three-way field merge a landing runs

What `mochi land` has at a typed path: the field document of the change's
**base**, of **main** as it is about to land on, and of the **change** itself.
`hist3` turns those three into a field history — one change that sets every
base field, then two concurrent changes, each setting the fields its side
changed — and the merge is then the kind's own `conflictKeys` and `docOf` on
that history. Nothing reimplements the merge.

`hist3_hist` is the obligation that makes this meaningful: the history is well
formed, so `fields_iff_spec` applies and the report is exactly the serial
specification of the two sides' edits. In particular:

* a field only one side changed takes that side's value;
* a field both sides changed to the *same* value is clean (the line merge
  conflicts here: two concurrent inserts of equal text are distinct atoms);
* a field both sides changed differently conflicts, and `conflictKeys` names
  it and no other.

Ids: the base's ops are `0 … |keys b| - 1` with empty pasts, then each side's
ops follow, all of them having seen exactly the base. So neither side saw the
other, which is what makes their edits concurrent.
-/

namespace Mochi.Fields

/-- A field document as data: the key's value is its first entry. -/
abbrev Fs := List (Key × Val)

def dOf (fs : Fs) : Doc := fun k => fs.lookup k

/-- The keys of a document, once each. -/
def keyList (fs : Fs) : List Key := (fs.map (·.1)).eraseDups

theorem mem_keyList {fs : Fs} {k : Key} : k ∈ keyList fs ↔ ∃ e ∈ fs, e.1 = k := by
  unfold keyList
  rw [List.mem_eraseDups, List.mem_map]

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
    rw [List.eraseDups_cons]
    have hlen : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter] at hm
    simp at hm
termination_by l => l.length

theorem keyList_nodup (fs : Fs) : (keyList fs).Nodup := nodup_eraseDups _

/-- The keys of three documents, once each. -/
def keys3 (b h n : Fs) : List Key := keyList (b ++ h ++ n)

/-- The fields one side changed against the base. -/
def diffKeys (b s : Fs) : List Key := (keys3 b s s).filter fun k => !(dOf s k == dOf b k)

theorem mem_diffKeys {b s : Fs} {k : Key} :
    k ∈ diffKeys b s ↔ k ∈ keys3 b s s ∧ dOf s k ≠ dOf b k := by
  unfold diffKeys
  rw [List.mem_filter]
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨h₁, by simpa using h₂⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨h₁, by simpa using h₂⟩

theorem diffKeys_nodup (b s : Fs) : (diffKeys b s).Nodup :=
  (keyList_nodup _).filter _

/-- Ops setting each of `ks` to its value in `s`, with ids from `start` and a
common past. -/
def setOps (start : Nat) (past : List Nat) (s : Fs) : List Key → List Op
  | [] => []
  | k :: ks => ⟨start, k, dOf s k, past⟩ :: setOps (start + 1) past s ks

theorem mem_setOps : ∀ {start : Nat} {past : List Nat} {s : Fs} {ks : List Key} {o : Op},
    o ∈ setOps start past s ks →
    o.key ∈ ks ∧ o.val = dOf s o.key ∧ o.past = past ∧ start ≤ o.id
  | _, _, _, [], o, h => by simp [setOps] at h
  | start, past, s, k :: ks, o, h => by
    rw [setOps, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self .., rfl, rfl, Nat.le_refl _⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_setOps h
      exact ⟨List.mem_cons_of_mem _ h₁, h₂, h₃, Nat.le_of_succ_le h₄⟩

theorem setOps_lt : ∀ {start : Nat} {past : List Nat} {s : Fs} {ks : List Key} {o : Op},
    o ∈ setOps start past s ks → o.id < start + ks.length
  | _, _, _, [], o, h => by simp [setOps] at h
  | start, past, s, k :: ks, o, h => by
    rw [setOps, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have hb : o.id < start + 1 + ks.length := setOps_lt h
      have hc : (k :: ks).length = ks.length + 1 := by simp
      omega

/-- Every key of `ks` has an op. -/
theorem setOps_mem_of_key : ∀ {start : Nat} {past : List Nat} {s : Fs} {ks : List Key} {k : Key},
    k ∈ ks → ∃ o ∈ setOps start past s ks, o.key = k
  | _, _, _, [], k, h => absurd h List.not_mem_nil
  | start, past, s, k' :: ks, k, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨⟨start, k, dOf s k, past⟩, List.mem_cons_self .., rfl⟩
    · obtain ⟨o, ho, hk⟩ := setOps_mem_of_key (start := start + 1) (past := past) (s := s) h
      exact ⟨o, List.mem_cons_of_mem _ ho, hk⟩

/-- With `ks` duplicate-free, a key has only one op. -/
theorem setOps_unique : ∀ {start : Nat} {past : List Nat} {s : Fs} {ks : List Key},
    ks.Nodup → ∀ {o p : Op}, o ∈ setOps start past s ks → p ∈ setOps start past s ks →
    o.key = p.key → o = p
  | _, _, _, [], _, _, _, ho, _, _ => by simp [setOps] at ho
  | start, past, s, k :: ks, hnd, o, p, ho, hp, hk => by
    rw [List.nodup_cons] at hnd
    rw [setOps, List.mem_cons] at ho hp
    rcases ho with rfl | ho <;> rcases hp with rfl | hp
    · rfl
    · exact absurd ((mem_setOps hp).1) (by rw [← hk]; exact hnd.1)
    · exact absurd ((mem_setOps ho).1) (by rw [hk]; exact hnd.1)
    · exact setOps_unique hnd.2 ho hp hk

theorem setOps_ids : ∀ {start : Nat} {past : List Nat} {s : Fs} {ks : List Key} {i : Nat},
    i < ks.length → ∃ o ∈ setOps start past s ks, o.id = start + i
  | _, _, _, [], i, h => by simp at h
  | start, past, s, k :: ks, 0, _ =>
    ⟨⟨start, k, dOf s k, past⟩, List.mem_cons_self .., by simp⟩
  | start, past, s, k :: ks, i + 1, h => by
    have hc : (k :: ks).length = ks.length + 1 := by simp
    have h' : i < ks.length := by omega
    obtain ⟨o, ho, hid⟩ := setOps_ids (start := start + 1) (past := past) (s := s) h'
    exact ⟨o, List.mem_cons_of_mem _ ho, by omega⟩

/-! ## The history -/

/-- The base's ops: one per key, each seeing nothing. -/
def baseOps (b : Fs) : List Op := setOps 0 [] b (keyList b)

/-- What both sides saw: every base op. -/
def basePast (b : Fs) : List Nat := List.range (keyList b).length

/-- The ops of one side: the fields it changed, having seen the base. -/
def sideOps (start : Nat) (b s : Fs) : List Op := setOps start (basePast b) s (diffKeys b s)

theorem baseOps_eq (b : Fs) : baseOps b = setOps 0 [] b (keyList b) := rfl

theorem sideOps_eq (start : Nat) (b s : Fs) :
    sideOps start b s = setOps start (basePast b) s (diffKeys b s) := rfl

/-- The history of a three-way merge: the base, then two concurrent sides. -/
def hist3 (b h n : Fs) : List Op :=
  baseOps b ++ sideOps (keyList b).length b h
    ++ sideOps ((keyList b).length + (diffKeys b h).length) b n

/-! ## It is a well-formed history

So `fields_iff_spec` applies: the merge of a typed path is the serial
specification of the two sides' edits. -/

/-- Appending ops with fresh ids and a fixed, present, downward-closed past. -/
theorem hist_setOps : ∀ {ops : List Op} {start : Nat} {past : List Nat} {s : Fs}
    (ks : List Key), Hist ops → (∀ o ∈ ops, o.id < start) →
    (∀ i ∈ past, i ∈ ops.map (·.id)) →
    (∀ p ∈ ops, p.id ∈ past → ∀ i ∈ p.past, i ∈ past) →
    (∀ i ∈ past, i < start) →
    Hist (ops ++ setOps start past s ks)
  | ops, start, past, s, [], h, _, _, _, _ => by
    rw [setOps, List.append_nil]; exact h
  | ops, start, past, s, k :: ks, h, hlt, hp, hc, hpl => by
    have hfresh : start ∉ ops.map (·.id) := by
      intro hm
      obtain ⟨o, ho, hid⟩ := List.mem_map.1 hm
      have := hlt o ho
      omega
    have hstep : Hist (ops ++ [⟨start, k, dOf s k, past⟩]) :=
      Hist.snoc h hfresh hp hc
    have hnext := hist_setOps (ops := ops ++ [⟨start, k, dOf s k, past⟩])
      (start := start + 1) (past := past) (s := s) ks hstep
      (by
        intro o ho
        rcases List.mem_append.1 ho with ho | ho
        · have := hlt o ho; omega
        · rw [List.mem_singleton] at ho; rw [ho]; exact Nat.lt_succ_self start)
      (by
        intro i hi
        rw [List.map_append]
        exact List.mem_append_left _ (hp i hi))
      (by
        intro q hqm hid i hi
        rcases List.mem_append.1 hqm with hqm | hqm
        · exact hc q hqm hid i hi
        · rw [List.mem_singleton] at hqm
          rw [hqm] at hid
          have hs : start ∈ past := hid
          have := hpl _ hs
          omega)
      (fun i hi => by have := hpl i hi; omega)
    rw [List.append_assoc] at hnext
    exact hnext

theorem hist_baseOps (b : Fs) : Hist (baseOps b) := by
  have hb := hist_setOps (ops := ([] : List Op)) (start := 0) (past := ([] : List Nat)) (s := b)
    (keyList b) Hist.nil (fun o ho => absurd ho List.not_mem_nil)
    (fun i hi => absurd hi List.not_mem_nil)
    (fun p hp => absurd hp List.not_mem_nil) (fun i hi => absurd hi List.not_mem_nil)
  rw [List.nil_append] at hb
  exact hb

/-- **The obligation**: the three-way history is well formed, so
`fields_iff_spec` applies to the merge of a typed path. -/
theorem hist3_hist (b h n : Fs) : Hist (hist3 b h n) := by
  have hbase := hist_baseOps b
  have hlt : ∀ i ∈ basePast b, i < (keyList b).length := by
    intro i hi; rw [basePast, List.mem_range] at hi; exact hi
  have hpast : ∀ i ∈ basePast b, i ∈ (baseOps b).map (·.id) := by
    intro i hi
    obtain ⟨o, ho, hid⟩ :=
      setOps_ids (start := 0) (past := ([] : List Nat)) (s := b) (hlt i hi)
    refine List.mem_map.2 ⟨o, ho, ?_⟩
    rw [hid]; omega
  have hbaseLt : ∀ o ∈ baseOps b, o.id < (keyList b).length := by
    intro o ho
    rw [baseOps_eq] at ho
    have hb : o.id < 0 + (keyList b).length := setOps_lt ho
    omega
  have hclosed : ∀ p ∈ baseOps b, p.id ∈ basePast b → ∀ i ∈ p.past, i ∈ basePast b := by
    intro p hp _ i hi
    rw [baseOps_eq] at hp
    have he : p.past = [] := (mem_setOps hp).2.2.1
    rw [he] at hi
    exact absurd hi List.not_mem_nil
  have h1 : Hist (baseOps b ++ sideOps (keyList b).length b h) :=
    hist_setOps _ hbase hbaseLt hpast hclosed hlt
  refine hist_setOps (ops := baseOps b ++ sideOps (keyList b).length b h) _ h1 ?_ ?_ ?_ ?_
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · have := hbaseLt o ho; omega
    · rw [sideOps_eq] at ho
      have := setOps_lt ho
      omega
  · intro i hi
    rw [List.map_append]
    exact List.mem_append_left _ (hpast i hi)
  · intro p hp hid i hi
    rcases List.mem_append.1 hp with hp | hp
    · exact hclosed p hp hid i hi
    · rw [sideOps_eq] at hp
      have h1 : (keyList b).length ≤ p.id := (mem_setOps hp).2.2.2
      have h2 := hlt _ hid
      omega
  · intro i hi
    have := hlt i hi
    omega

/-! ## The merge, on manifests

The three behaviours C15c asks for, run through `hist3` exactly as a landing
will: the base, main's document and the change's document in, the kind's
`conflictKeys` and `docOf` out. -/

namespace Three

def kVer : Key := ["version"]
def kBat : Key := ["packages", "batteries", "rev"]
def kPls : Key := ["packages", "plausible", "rev"]
def kNew : Key := ["packages", "aesop", "rev"]

/-- The base both agents started from. -/
def base : Fs := [(kVer, "\"1.1.0\""), (kBat, "\"aaaa\""), (kPls, "\"bbbb\"")]

/-- One agent bumped `batteries` and landed first. -/
def headBat : Fs := [(kVer, "\"1.1.0\""), (kBat, "\"cccc\""), (kPls, "\"bbbb\"")]

/-- The other bumped `plausible`. -/
def minePls : Fs := [(kVer, "\"1.1.0\""), (kBat, "\"aaaa\""), (kPls, "\"dddd\"")]

/-- … or bumped `batteries` to a different revision. -/
def mineBat : Fs := [(kVer, "\"1.1.0\""), (kBat, "\"eeee\""), (kPls, "\"bbbb\"")]

/-- … or to the same revision. -/
def mineBatSame : Fs := [(kVer, "\"1.1.0\""), (kBat, "\"cccc\""), (kPls, "\"bbbb\"")]

/-- … or added a dependency. -/
def mineAdd : Fs :=
  [(kVer, "\"1.1.0\""), (kBat, "\"aaaa\""), (kPls, "\"bbbb\""), (kNew, "\"ffff\"")]

/-- … or dropped one. -/
def mineDrop : Fs := [(kVer, "\"1.1.0\""), (kBat, "\"aaaa\"")]

/-- … or dropped the one the other side bumped. -/
def mineDropBat : Fs := [(kVer, "\"1.1.0\""), (kPls, "\"bbbb\"")]

-- what each side changed
#guard diffKeys base headBat == [kBat]
#guard diffKeys base minePls == [kPls]
#guard diffKeys base base == []

-- B1: different dependencies merge cleanly, both bumps kept
#guard conflictKeys (hist3 base headBat minePls) == []
#guard docOf (hist3 base headBat minePls) kBat == some "\"cccc\""
#guard docOf (hist3 base headBat minePls) kPls == some "\"dddd\""
#guard docOf (hist3 base headBat minePls) kVer == some "\"1.1.0\""
-- and the other way round, for the other landing order
#guard conflictKeys (hist3 base minePls headBat) == []
#guard docOf (hist3 base minePls headBat) kBat == some "\"cccc\""
#guard docOf (hist3 base minePls headBat) kPls == some "\"dddd\""

-- B2: the same dependency to different revisions conflicts on that field only
#guard conflictKeys (hist3 base headBat mineBat) == [kBat]
#guard valuesAt (hist3 base headBat mineBat) kBat == [some "\"cccc\"", some "\"eeee\""]
#guard docOf (hist3 base headBat mineBat) kPls == some "\"bbbb\""
#guard docOf (hist3 base headBat mineBat) kVer == some "\"1.1.0\""
#guard conflictAtB (hist3 base headBat mineBat) kPls == false

-- B3: the same dependency to the same revision merges cleanly
#guard cleanB (hist3 base headBat mineBatSame) == true
#guard docOf (hist3 base headBat mineBatSame) kBat == some "\"cccc\""

-- adding a dependency while the other side bumps one
#guard cleanB (hist3 base headBat mineAdd) == true
#guard docOf (hist3 base headBat mineAdd) kNew == some "\"ffff\""
#guard docOf (hist3 base headBat mineAdd) kBat == some "\"cccc\""

-- dropping a dependency while the other side bumps a different one
#guard cleanB (hist3 base headBat mineDrop) == true
#guard docOf (hist3 base headBat mineDrop) kPls == none
#guard docOf (hist3 base headBat mineDrop) kBat == some "\"cccc\""
-- but dropping the field the other side bumped conflicts, on that field only
#guard diffKeys base mineDropBat == [kBat]
#guard conflictKeys (hist3 base headBat mineDropBat) == [kBat]
#guard valuesAt (hist3 base headBat mineDropBat) kBat == [some "\"cccc\"", none]
#guard docOf (hist3 base headBat mineDropBat) kPls == some "\"bbbb\""

-- nothing changed on either side: the base stands
#guard cleanB (hist3 base base base) == true
#guard docOf (hist3 base base base) kBat == some "\"aaaa\""

/-! ## The toolchain -/

def kTool : Key := ["toolchain"]
def tbase : Fs := [(kTool, "leanprover/lean4:v4.34.1")]
def tHead : Fs := [(kTool, "leanprover/lean4:v4.35.0")]
def tMine : Fs := [(kTool, "leanprover/lean4:v4.36.0")]
def tSame : Fs := [(kTool, "leanprover/lean4:v4.35.0")]

#guard conflictKeys (hist3 tbase tHead tMine) == [kTool]
#guard cleanB (hist3 tbase tHead tSame) == true
#guard docOf (hist3 tbase tHead tSame) kTool == some "leanprover/lean4:v4.35.0"
#guard cleanB (hist3 tbase tbase tMine) == true
#guard docOf (hist3 tbase tbase tMine) kTool == some "leanprover/lean4:v4.36.0"

end Three
end Mochi.Fields
