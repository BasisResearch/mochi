import Mochi.Foot.LandTreeMemo

/-! Positive text answers, local to one land child. At most 8M pointer slots
and 64 MiB of payload are retained. Only flat-table IDs are prefetched;
unknown IDs, negative answers and entries beyond either bound keep the old
reader. The table need not be valid for the equality below. -/
namespace Mochi.Foot.LandTextCache
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote

def OK (get : Nat → Option ByteArray) (a : Array (Option ByteArray)) : Prop :=
  ∀ i b, a[i]? = some (some b) → get i = some b

theorem set_ok (get : Nat → Option ByteArray) (a : Array (Option ByteArray))
    (h : OK get a) (i : Nat) (b : ByteArray) (hb : get i = some b) :
    OK get (a.setIfInBounds i (some b)) := by
  intro j c hc
  rw [Array.getElem?_setIfInBounds] at hc
  split at hc
  · next hij =>
    subst j
    split at hc
    · cases hc; exact hb
    · cases hc
  · exact h j c hc

def add (get : Nat → Option ByteArray) (s : Array (Option ByteArray) × Nat) (i : Nat) :
    Array (Option ByteArray) × Nat :=
  if i < s.1.size && !((s.1[i]?.getD none).isSome) then
    match get i with
    | some b => if s.2 + b.size ≤ 64*1024*1024 then
        (s.1.setIfInBounds i (some b), s.2 + b.size) else s
    | none => s
  else s

theorem add_ok (get : Nat → Option ByteArray) (s : Array (Option ByteArray) × Nat)
    (h : OK get s.1) (i : Nat) : OK get (add get s i).1 := by
  unfold add
  split
  · cases hb : get i with
    | none => exact h
    | some b =>
      dsimp only
      split
      · exact set_ok get s.1 h i b hb
      · exact h
  · exact h

def fill (get : Nat → Option ByteArray) (ids : List Nat) (n : Nat) : Array (Option ByteArray) :=
  (ids.foldl (add get) (Array.replicate n none,0)).1

theorem fill_ok (get : Nat → Option ByteArray) (ids : List Nat) (n : Nat) : OK get (fill get ids n) := by
  have aux : ∀ (ids : List Nat) (s : Array (Option ByteArray) × Nat), OK get s.1 →
      OK get (ids.foldl (add get) s).1 := by
    intro ids
    induction ids with
    | nil => intros; assumption
    | cons i ids ih =>
      intro s hs
      exact ih _ (add_ok get s hs i)
  unfold fill
  apply aux
  intro i b h
  simp only [Array.getElem?_replicate] at h
  split at h <;> cases h

@[noinline] def make (tab : Option TabI) (R : Rd) : Thunk (Array (Option ByteArray)) :=
  Thunk.mk fun _ =>
    let ids := match tab with
      | none => []
      | some t => t.m.toList.flatMap fun (_,v) => v
    fill R.text ids (min R.nextId (8*1024*1024))

def read (get : Nat → Option ByteArray) (memo : Thunk (Array (Option ByteArray)))
    (x : Nat) : Option ByteArray :=
  match memo.get[x]?.getD none with
  | some b => some b
  | none => get x

theorem read_eq (tab : Option TabI) (R : Rd) : read R.text (make tab R) = R.text := by
  funext x
  unfold read
  have h := fill_ok R.text
    (match tab with | none => [] | some t => t.m.toList.flatMap fun (_,v) => v)
    (min R.nextId (8*1024*1024))
  change OK R.text (make tab R).get at h
  cases he : (make tab R).get[x]? with
  | none => rfl
  | some o =>
    cases o with
    | none => rfl
    | some b => exact (h x b he).symm

@[noinline] def reader (tab : Option TabI) (R : Rd) : Rd :=
  let memo := make tab R
  {R with text := read R.text memo}

theorem reader_eq (tab : Option TabI) (R : Rd) : reader tab R = R := by
  unfold reader
  dsimp only
  rw [read_eq]

def snapshot (tab : Option TabI) (S : RdMachine.SnapF) : RdMachine.SnapF :=
  {S with rd := S.rd.map fun D => {D with reads := reader tab D.reads}}

theorem snapshot_eq (tab : Option TabI) (S : RdMachine.SnapF) : snapshot tab S = S := by
  unfold snapshot
  simp only [reader_eq]
  cases S with
  | mk o ot l rd => cases rd <;> rfl

@[noinline] def plan (tab : Option TabI) (cache : KeyCache) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (req : ReqB)
    (S : RdMachine.SnapF) : Plan :=
  match req with
  | .agent (.land ..) _ => LandTreeMemo.plan tab cache prov rows now req (snapshot tab S)
  | _ => LandTreeMemo.plan tab cache prov rows now req S

theorem plan_eq (tab cache prov rows now req S) :
    plan tab cache prov rows now req S = LandTreeMemo.plan tab cache prov rows now req S := by
  unfold plan
  split <;> simp only [snapshot_eq]

theorem plan_sound (tab cache prov rows now req S T)
    (h : RdMachine.RelF2 S T) (I : InvSnap T)
    (hc : ∀ D, S.rd = .ok D → cache.Valid D.reads)
    (ht : ∀ st, T.st = .ok st → TabIFor st tab) :
    plan tab cache prov rows now req S = RepairGate.guardB req T (mkOfGTU prov rows none none now req T) := by
  rw [plan_eq]
  exact LandTreeMemo.plan_sound tab cache prov rows now req S T h I hc ht

#print axioms set_ok
#print axioms add_ok
#print axioms fill_ok
#print axioms read_eq
#print axioms reader_eq
#print axioms snapshot_eq
#print axioms plan_eq
#print axioms plan_sound
end Mochi.Foot.LandTextCache
