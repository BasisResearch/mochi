import Mochi.Foot.LocalLandQueries

/-! Request-local snapshot sharing. The cache retains only the named base and
small workspace files; every miss uses the original query. -/
namespace Mochi.Foot.LocalQueryCache
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

abbrev Memo := Std.HashMap Path (Thunk FRC)

def fill (N : Rd) (n : Nat) (ps : List Path) (m : Memo) : Memo :=
  ps.foldl (fun a p => a.insert p (Thunk.mk fun _ => N.snap n p)) m

theorem fill_inv (N : Rd) (n : Nat) : ∀ (ps : List Path) (m : Memo),
    (∀ p, m[p]? = none ∨ ∃ t, m[p]? = some t ∧ t.get = N.snap n p) →
    ∀ p, (fill N n ps m)[p]? = none ∨
      ∃ t, (fill N n ps m)[p]? = some t ∧ t.get = N.snap n p := by
  intro ps
  induction ps with
  | nil => intro m hm; exact hm
  | cons q ps ih =>
    intro m hm
    apply ih
    intro p
    simp only [Std.HashMap.getElem?_insert]
    split
    · next h =>
      have he : q = p := by simpa using h
      subst p
      exact .inr ⟨_,rfl,rfl⟩
    · exact hm p

def memo (N : Rd) (n : Nat) (ps : List Path) : Thunk Memo :=
  Thunk.mk fun _ => fill N n ps {}

def lookup (N : Rd) (n : Nat) (ps : List Path) (m : Thunk Memo) (i : Nat) (p : Path) : FRC :=
  if i == n then match m.get[p]? with
    | some t => t.get
    | none => N.snap i p
  else N.snap i p

theorem lookup_eq (N : Rd) (n : Nat) (ps : List Path) (i : Nat) (p : Path) :
    lookup N n ps (memo N n ps) i p = N.snap i p := by
  unfold lookup
  split
  · next h =>
    have he : i = n := by simpa using h
    subst i
    have hm := fill_inv N n ps {} (fun _ => .inl (by simp)) p
    change (match (fill N n ps {})[p]? with | some t => t.get | none => N.snap n p) = _
    rcases hm with hm | ⟨t,hm,ht⟩
    · rw [hm]
    · rw [hm]; exact ht
  · rfl

def atBase (N : Rd) (n : Nat) (ps : List Path) : Rd :=
  let m := memo N n ps
  {N with snap := lookup N n ps m}

theorem atBase_eq (N : Rd) (n : Nat) (ps : List Path) : atBase N n ps = N := by
  have hs : lookup N n ps (memo N n ps) = N.snap := by
    funext i p
    exact lookup_eq N n ps i p
  unfold atBase
  dsimp only
  rw [hs]

def headMemo (N : Rd) (ps : List Path) : Rd :=
  let H : Rd := {N with snap := fun _ p => N.head p}
  let C := atBase H 0 ps
  {N with head := C.snap 0}

theorem headMemo_eq (N : Rd) (ps : List Path) : headMemo N ps = N := by
  unfold headMemo
  dsimp only
  rw [atBase_eq]

def smallKeys (get : Path → FRC) (files : WorkspaceB) : List Path :=
  let allow := Std.HashSet.ofList ((files.filter fun f => f.2.size ≤ 65536).map Prod.fst)
  let tops := (get treePath).treeOps.toList
  ((liveFiles tops (lenientTree tops)).filter fun f => allow.contains f.2).map
    (fun f => fileKey f.1)

@[noinline] def reader (N : Rd) (req : ReqB) : Rd :=
  match req with
  | .agent _ inp =>
    match Base.parse inp.base.toList with
    | some (.change n) =>
      let keys := smallKeys (N.snap n) inp.files
      headMemo (atBase N n keys) keys
    | some (.head _) => headMemo N (smallKeys N.head inp.files)
    | none => N
  | _ => N

theorem reader_eq (N : Rd) (req : ReqB) : reader N req = N := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases h : Base.parse inp.base.toList with
    | none => simp only [reader,h]
    | some b => cases b <;> simp only [reader,h,headMemo_eq,atBase_eq]

#print axioms reader_eq
end Mochi.Foot.LocalQueryCache
