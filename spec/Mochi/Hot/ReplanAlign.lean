import Mochi.Hot.ReportPaths
import Mochi.Remote.PlanChild

/-! Request-local LCS alignment. The exact document encodings identify a hit;
allocation is outside the cache. An alignment can therefore serve a snapshot
emitted with new ids, as well as a displayed hunk. -/
namespace Mochi.Impl.Agent.ReplanAlign
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

def key (a b : List Bytes) : ByteArray :=
  ((Codec.prod (Codec.list Codec.bytes) (Codec.list Codec.bytes)).enc (a, b)).toByteArray

theorem key_inj {a b a' b' : List Bytes} (h : key a b = key a' b') : a = a' ∧ b = b' := by
  have he := congrArg ByteArray.toList h
  simp only [key, BA.toList_toByteArray] at he
  have hd := congrArg (Codec.prod (Codec.list Codec.bytes) (Codec.list Codec.bytes)).decode he
  simp only [Codec.decode_encode, Option.some.injEq, Prod.mk.injEq] at hd
  exact hd

structure Entry where
  input : ByteArray
  pairs : List (Nat × Nat)

abbrev Memo := List Entry

def Sound (m : Memo) : Prop :=
  ∀ e ∈ m, ∀ a b, e.input = key a b → e.pairs = lcsPairs a b

theorem empty_sound : Sound [] := by simp [Sound]

/-- The empty marker cannot alias an encoded document pair. -/
theorem key_ne_empty (a b : List Bytes) : key a b ≠ ByteArray.empty := by
  intro h
  have he := congrArg ByteArray.toList h
  simp only [key, BA.toList_toByteArray] at he
  simp only [Codec.prod, Codec.list, ByteArray.toList_empty] at he
  change ((Codec.encNat a.length ++ a.flatMap Codec.bytes.enc) ++
    (Codec.encNat b.length ++ b.flatMap Codec.bytes.enc)) = [] at he
  have hn : Codec.encNat a.length = [] :=
    (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 he).1).1
  rw [Codec.encNat] at hn
  split at hn <;> simp at hn

/-- Cheap alignments need no key allocation or retention. The cutoff controls
cost only; either branch returns the exact original alignment. -/
def fresh (a b : List Bytes) : Entry :=
  let pairs := lcsPairs a b
  let k := if 2048 ≤ a.length + b.length - 2 * pairs.length then key a b else ByteArray.empty
  ⟨k, pairs⟩

theorem fresh_eq (a b : List Bytes) : (fresh a b).pairs = lcsPairs a b := rfl

theorem fresh_sound (a b : List Bytes) : Sound [fresh a b] := by
  intro e he a' b' hk
  simp only [List.mem_singleton] at he
  subst e
  dsimp only [fresh] at hk ⊢
  split at hk
  · obtain ⟨ha, hb⟩ := key_inj hk
    rw [ha, hb]
  · exact False.elim (key_ne_empty a' b' hk.symm)

def get (m : Memo) (a b : List Bytes) : Entry :=
  if m.isEmpty then fresh a b else
  let k := key a b
  match m.find? (fun e => decide (e.input = k)) with
  | some e => e
  | none => fresh a b

theorem get_hit {m : Memo} {a b : List Bytes} {e : Entry}
    (h : m.find? (fun e => decide (e.input = key a b)) = some e) : get m a b = e := by
  cases m with
  | nil => simp at h
  | cons q qs => simp only [get, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, h]

theorem get_eq {m : Memo} (h : Sound m) (a b : List Bytes) :
    (get m a b).pairs = lcsPairs a b := by
  unfold get
  split
  · rfl
  · dsimp only
    split
    · rename_i e he
      have hk := List.find?_some (p := fun e : Entry => decide (e.input = key a b)) (a := e) (l := m) he
      exact h e (List.mem_of_find?_eq_some he) a b (of_decide_eq_true hk)
    · rfl

theorem get_sound {m : Memo} (h : Sound m) (a b : List Bytes) : Sound [get m a b] := by
  unfold get
  split
  · exact fresh_sound a b
  · dsimp only
    split
    · rename_i e he
      intro q hq a' b' hk
      simp only [List.mem_singleton] at hq
      subst q
      exact h e (List.mem_of_find?_eq_some he) a' b' hk
    · exact fresh_sound a b

def hunk (m : Memo) (a b : List Bytes) : String × Entry :=
  let e := get m a b
  (Report.render 2 200 (Report.segsOf a b e.pairs), e)

theorem hunk_eq {m : Memo} (h : Sound m) (a b : List Bytes) :
    (hunk m a b).1 = Report.hunks a b := by
  simp only [hunk, get_eq h, Report.hunks, Report.diffSegs]

def withHunks {α : Type} (fn : List Bytes → List Bytes → α) (st : FState) (src : Repo.Src) (c : Change R) (r : Report) :
    List (List String × α) × List (List String × ChangeId × α) :=
  let wv := st.changeView c.id
  let wc := fileCache wv
  let hc := fileCache st.headView
  let kp := keyPathV src (Repo.files src)
  let confPaths := (r.conflicts.filterMap kp).eraseDups
  let stalePaths := ((r.staleBy.flatMap (·.2)).filterMap kp).eraseDups.filter (· ∉ confPaths)
  let changed := stalePaths.filterMap fun p => do
    let a ← wc.lookup p
    let b ← hc.lookup p
    if a == b then none else some (p, fn a b)
  let sideH := r.conflicts.flatMap fun k => match k, kp k with
    | ["f", n], some p => match n.toNat? with
      | some f =>
        let sd := sides st f
        let own := match sd.find? (·.1 == c.id) with
          | some (_, b) => some (splitLines b)
          | none => wc.lookup p
        match own with
        | some a => (sd.filter (·.1 != c.id)).map fun (i, b) => (p, i, fn a (splitLines b))
        | none => []
      | none => []
    | _, _ => []
  (changed, sideH)

def mapReport {α β : Type} (f : α → β)
    (r : List (List String × α) × List (List String × ChangeId × α)) :=
  (r.1.map fun (p, a) => (p, f a), r.2.map fun (p, i, a) => (p, i, f a))

theorem withHunks_map {α β : Type} (f : List Bytes → List Bytes → α) (g : α → β)
    (st : FState) (src : Repo.Src) (c : Change R) (r : Report) :
    mapReport g (withHunks f st src c r) = withHunks (fun a b => g (f a b)) st src c r := by
  unfold withHunks mapReport
  dsimp only
  simp only [List.map_filterMap, List.map_flatMap]
  refine Prod.ext ?_ ?_
  · refine congrFun (congrArg List.filterMap ?_) _
    funext p
    cases (fileCache (st.changeView c.id)).lookup p <;>
      cases (fileCache st.headView).lookup p <;> simp only [Option.bind_eq_bind,
        Option.bind_none, Option.bind_some] <;> try rfl
    split <;> rfl
  · refine congrFun (congrArg List.flatMap ?_) _
    funext k
    split <;> (try rfl)
    split <;> (try rfl)
    split <;> first | rfl | simp only [List.map_map, Function.comp_def]

def report (m : Memo) (st : FState) (src : Repo.Src) (c : Change R) (r : Report) :
    (List (List String × String) × List (List String × ChangeId × String)) × Memo :=
  let rs := withHunks (hunk m) st src c r
  (mapReport Prod.fst rs, rs.1.map (·.2.2) ++ rs.2.map (·.2.2.2))

theorem report_eq {m : Memo} (h : Sound m) (st : FState) (src : Repo.Src)
    (c : Change R) (r : Report) : (report m st src c r).1 = reportHunks st src c r := by
  rw [reportHunks_eq_M]
  unfold report
  dsimp only
  rw [withHunks_map]
  simp only [hunk_eq h]
  unfold withHunks reportHunksM
  simp only [keyPathV_eq]
  rfl

theorem report_sound {m : Memo} (h : Sound m) (st : FState) (src : Repo.Src)
    (c : Change R) (r : Report) : Sound (report m st src c r).2 := by
  unfold report
  have hx := withHunks_map (fun a b : List Bytes => (a, b))
    (fun ab => hunk m ab.1 ab.2) st src c r
  dsimp only at hx
  rw [← hx]
  intro e he a b hk
  simp only [mapReport, List.map_map, Function.comp_def, List.mem_append,
    List.mem_map] at he
  rcases he with ⟨x, _, he⟩ | ⟨x, _, he⟩
  · rw [← he] at hk ⊢
    exact get_sound h x.2.1 x.2.2 _ (List.mem_singleton_self _) a b hk
  · rw [← he] at hk ⊢
    exact get_sound h x.2.2.1 x.2.2.2 _ (List.mem_singleton_self _) a b hk

theorem append_sound {a b : Memo} (ha : Sound a) (hb : Sound b) : Sound (a ++ b) := by
  intro e he x y hk
  rcases List.mem_append.1 he with h | h
  · exact ha e h x y hk
  · exact hb e h x y hk

/-- Conservative payload plus list/pair estimate. Retain a prefix within eight
MiB; an oversized suffix affects performance only. -/
def entryBytes (e : Entry) : Nat := 128 + e.input.size + 64 * e.pairs.length

def retain : Nat → Memo → Memo
  | _, [] => []
  | budget, e :: es =>
    if entryBytes e ≤ budget then e :: retain (budget - entryBytes e) es else retain budget es

theorem retain_sound {m : Memo} (h : Sound m) (n : Nat) : Sound (retain n m) := by
  induction m generalizing n with
  | nil => exact empty_sound
  | cons e es ih =>
    have hr : Sound es := fun x hx => h x (List.mem_cons_of_mem _ hx)
    dsimp only [retain]
    split
    · intro x hx a b hk
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h _ (List.mem_cons_self ..) a b hk
      · exact ih hr _ x hx a b hk
    · exact ih hr _

def uniqueLoop : Memo → Memo → Memo
  | [], acc => acc
  | e :: es, acc =>
    uniqueLoop es (if acc.any (fun q => decide (q.input = e.input)) then acc else e :: acc)

theorem uniqueLoop_sound {m acc : Memo} (h : Sound m) (ha : Sound acc) :
    Sound (uniqueLoop m acc) := by
  induction m generalizing acc with
  | nil => exact ha
  | cons e es ih =>
    have ht : Sound es := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have he : Sound [e] := fun x hx => by
      simp only [List.mem_singleton] at hx
      subst x
      exact h e (List.mem_cons_self ..)
    unfold uniqueLoop
    split
    · exact ih ht ha
    · exact ih ht (append_sound he ha)

def bound (m : Memo) : Memo := retain (8 * 1048576) (uniqueLoop (m.filter fun e => !e.input.isEmpty) []).reverse

theorem bound_sound {m : Memo} (h : Sound m) : Sound (bound m) :=
  retain_sound (fun e he => uniqueLoop_sound (fun q hq => h q (List.mem_filter.1 hq).1)
    empty_sound e (List.mem_reverse.1 he)) _

/-- Retain the alignment just used, when it fits; it is already available to
its caller even when the retention budget is exhausted. -/
def add (m : Memo) (e : Entry) : Memo :=
  if e.input.isEmpty then m else
  if m.any (fun q => decide (q.input = e.input)) then m else
  if m.foldl (fun n q => n + entryBytes q) 0 + entryBytes e ≤ 8 * 1048576 then e :: m else m

theorem add_sound {m : Memo} {e : Entry} (h : Sound m) (he : Sound [e]) : Sound (add m e) := by
  unfold add
  split
  · exact h
  · split
    · exact h
    · split
      · exact append_sound he h
      · exact h

def entryCodec : Codec Entry :=
  Codec.iso (Codec.prod Codec.barr (Codec.list (Codec.prod Codec.nat Codec.nat)))
    (fun p => ⟨p.1, p.2⟩) (fun e => (e.input, e.pairs)) (fun _ => rfl)

def memoCodec : Codec Memo := Codec.list entryCodec

def packetCodec : Codec (Mochi.Remote.Plan × Memo) := Codec.prod Mochi.Remote.C.plan memoCodec

theorem packet_roundtrip (p : Mochi.Remote.Plan) (m : Memo) :
    packetCodec.decode (packetCodec.enc (p, m)) = some (p, m) := Codec.decode_encode packetCodec _

/-- The original emitter with an explicit, reusable alignment. -/
def diffPairs (old : List (Nat × Bytes)) (new : List Bytes) (next : Nat)
    (p : List (Nat × Nat)) : Array (Nat × Mochi.Lines.Raw) × Array (Nat × Bytes) × Nat :=
  let a := old.map (·.2)
  let pairs := if validPairsF a.toArray new.toArray p then p else []
  let idsL := old.map (·.1)
  let ids := idsL.toArray
  let km := keepMapF pairs ids new.length
  let nk := nextKeptF km
  let kept : Std.HashSet Nat := pairs.foldl (keptStep ids) {}
  let (ops, n) := delLoopF kept idsL #[] next
  insLoopF km nk 0 new none ops #[] n

def diff (m : Memo) (old : List (Nat × Bytes)) (new : List Bytes) (next : Nat) :=
  diffPairs old new next (get m (old.map (·.2)) new).pairs

theorem diff_eq {m : Memo} (h : Sound m) (old : List (Nat × Bytes)) (new : List Bytes) (next : Nat) :
    diff m old new next = diffLinesF old new next := by
  simp only [diff, get_eq h]
  rfl

#print axioms report_eq
#print axioms report_sound
#print axioms diff_eq
#print axioms packet_roundtrip
end Mochi.Impl.Agent.ReplanAlign
