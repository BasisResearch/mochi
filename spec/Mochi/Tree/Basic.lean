/-!
# Trees: operations and histories

An inode is named by the id of the operation that made it. `mk p n k` makes a
file or directory called `n` in `p`; `mv f p n` moves (renames) `f` to `n` in
`p`; `rm f` removes `f`. As in Lines, every operation records `past`, the ids
of the operations its author had seen: `a` happened before `b` iff
`a.id ∈ b.past`. A move or removal acts on the location of `f` its author saw,
which `past` determines.
-/

namespace Mochi.Tree

abbrev OpId := Nat
abbrev Inode := OpId
abbrev Name := String

/-- What an inode is. `exe` and `link` are files: `exe` has the executable bit, `link` is a
symlink whose target is its content (C27-R-modes, Kiran's option A). A mode change (`Raw.chmod`)
can move an inode between the file kinds, which is what the mirror's keepmodes cannot do, but
never between file and `dir`: `ValidOn` forbids that, so file-ness is still the creation kind
(`kindOf`), which is why `liveFiles` and `IsDir` read the same as they always did. -/
inductive Kind where
  | file
  | dir
  | exe
  | link
  deriving DecidableEq, Repr

/-- The file kinds: everything but a directory. -/
def Kind.isFile : Kind → Bool
  | .dir => false
  | _ => true

/-- Is this inode a file? `none` (no creation op in view) is not. Every file-ness test in the
tree goes through this, so an executable file and a symlink are files wherever a plain file
is -- the silent half of C27-R-modes, since a `= some .file` test still COMPILES and would
quietly drop them from a checkout. -/
def isFileK : Option Kind → Bool
  | some k => k.isFile
  | none => false

inductive Parent where
  | root
  | inode (d : Inode)
  deriving DecidableEq, Repr

/-- A place in the tree: a parent directory and a name in it. -/
abbrev Loc := Parent × Name

inductive Raw where
  | mk (parent : Parent) (name : Name) (kind : Kind)
  | mv (f : Inode) (parent : Parent) (name : Name)
  | rm (f : Inode)
  /-- Set `f`'s mode: make it executable, a symlink, or a plain file again -- the thing the
  mirror's keepmodes cannot do. It carries the place it saw, so it IS a placement op, exactly
  a `mv` that also asserts a kind: the tree's existing merge, conflict rendering and every
  statement about placement therefore apply to it unchanged, and `placeOf` collapses a mode
  change and a concurrent one at the same place (`eraseDups`) instead of calling it a
  conflict. The price, stated plainly: a mode change concurrent with a RENAME is a tree
  conflict, because two placement tips name two places -- the same answer Mochi already gives
  for two concurrent renames. -/
  | chmod (f : Inode) (parent : Parent) (name : Name) (kind : Kind)
  deriving DecidableEq, Repr

structure Op where
  id : OpId
  raw : Raw
  past : List OpId
  deriving DecidableEq, Repr

/-- `a` happened before `b`. -/
def hb (a b : Op) : Bool := b.past.contains a.id

/-- The inode an op acts on. -/
def Op.inode (o : Op) : Inode :=
  match o.raw with
  | .mk .. => o.id
  | .mv f .. => f
  | .rm f => f
  | .chmod f .. => f

/-- A mode change: an op that says what an inode IS, not where it is. -/
def Op.isMode (o : Op) : Bool :=
  match o.raw with
  | .chmod .. => true
  | _ => false

/-- The kind an op asserts for its inode: a creation's or a mode change's. -/
def Op.modeKind (o : Op) : Option Kind :=
  match o.raw with
  | .mk _ _ k => some k
  | .chmod _ _ _ k => some k
  | _ => none

/-- Where an op puts its inode: a place, or nowhere (`rm`). A mode change carries the place
it saw, so it puts its inode back there -- it is a placement op, like a move to where the file
already is (C27-R-modes). -/
def Op.effect (o : Op) : Option Loc :=
  match o.raw with
  | .mk p n _ => some (p, n)
  | .mv _ p n => some (p, n)
  | .rm _ => none
  | .chmod _ p n _ => some (p, n)

/-- A live tree: where each live inode is. -/
abbrev Tree := Inode → Option Loc

/-- The sequential state: inode ↦ (place, alive). A removed inode stays as a
*tombstone* at its last place. -/
abbrev State := Inode → Option (Loc × Bool)

def State.empty : State := fun _ => none

def State.live (s : State) : Tree := fun f =>
  match s f with
  | some (l, true) => some l
  | _ => none

/-- `mk` and `mv` put the inode at their place, alive; `rm` makes it a tombstone. -/
def step (o : Op) (s : State) : State := fun f =>
  if f = o.inode then
    match o.effect with
    | some l => some (l, true)
    | none => (s f).map fun e => (e.1, false)
  else s f

def run (l : List Op) (s : State) : State := l.foldl (fun s o => step o s) s

/-- A schedule respects happens-before. -/
def respects : List Op → Bool
  | [] => true
  | o :: l => l.all (fun p => !hb p o) && respects l

/-! ## The specification -/

/-- `p` is the root, or reaches it through live entries. -/
inductive Rooted (t : Tree) : Parent → Prop
  | root : Rooted t .root
  | inode {f : Inode} {p : Parent} {n : Name} : t f = some (p, n) → Rooted t p → Rooted t (.inode f)

/-- A tree: every live entry hangs off the root (no orphan in a removed
directory, no cycle), and no directory has two live entries of the same name. -/
def IsTree (t : Tree) : Prop :=
  (∀ f l, t f = some l → Rooted t (.inode f)) ∧
  (∀ f g l, t f = some l → t g = some l → f = g)

/-- `ops` can produce `t`: some hb-respecting schedule. -/
def Exec (ops : List Op) (t : Tree) : Prop :=
  ∃ l, l.Perm ops ∧ respects l = true ∧ (run l State.empty).live = t

/-- The spec: every serial explanation agrees on `t`, and `t` is a tree. -/
def SpecDenotes (ops : List Op) (t : Tree) : Prop :=
  Exec ops t ∧ (∀ t', Exec ops t' → t' = t) ∧ IsTree t

/-! ## Well-formed histories -/

/-- The kind an inode was made with. -/
def kindOf (ops : List Op) (f : Inode) : Option Kind :=
  ops.findSome? fun o => match o.raw with
    | .mk _ _ k => if o.id = f then some k else none
    | _ => none

/-- `p` is the root or a live directory. -/
def IsDir (ops : List Op) (t : Tree) : Parent → Prop
  | .root => True
  | .inode d => t d ≠ none ∧ kindOf ops d = some .dir

/-- `p` is `f` or inside it. -/
inductive Within (t : Tree) (f : Inode) : Parent → Prop
  | self : Within t f (.inode f)
  | up {g : Inode} {p : Parent} {n : Name} : t g = some (p, n) → Within t f p → Within t f (.inode g)

/-- What an author may do on the tree `t` of their view `ops`. -/
def ValidOn (ops : List Op) (o : Op) (t : Tree) : Prop :=
  match o.raw with
  | .mk p n _ => IsDir ops t p ∧ ∀ g, t g ≠ some (p, n)
  | .mv f p n => t f ≠ none ∧ IsDir ops t p ∧ (∀ g, t g = some (p, n) → g = f) ∧ ¬ Within t f p
  | .rm f => t f ≠ none ∧ ∀ g p n, t g = some (p, n) → p ≠ .inode f
  -- a mode change needs its inode live and keeps it a file: a directory can never become a
  -- file and a file can never become a directory, so `kindOf` still decides file-ness
  -- a mode change needs its inode live and its place valid, exactly as a move does, and it
  -- keeps the inode a file: a directory never becomes a file and a file never becomes a
  -- directory, so `kindOf` still decides file-ness and `IsDir` reads as it always did
  | .chmod f p n k => t f ≠ none ∧ IsDir ops t p ∧ (∀ g, t g = some (p, n) → g = f) ∧
      ¬ Within t f p ∧ (kindOf ops f).any Kind.isFile ∧ k.isFile = true

/-- A history is built one op at a time. Each new op names a past that is a
downward-closed set of existing ops, its author's view is clean (the spec
denotes a tree), and the op makes sense on that tree. -/
inductive Hist : List Op → Prop
  | nil : Hist []
  | snoc {ops : List Op} {o : Op} {t : Tree} :
      Hist ops →
      o.id ∉ ops.map (·.id) →
      (∀ i ∈ o.past, i ∈ ops.map (·.id)) →
      (∀ p ∈ ops, p.id ∈ o.past → ∀ i ∈ p.past, i ∈ o.past) →
      SpecDenotes (ops.filter (fun p => o.past.contains p.id)) t →
      ValidOn (ops.filter (fun p => o.past.contains p.id)) o t →
      Hist (ops ++ [o])

/-! ## Executable versions, for tests -/

def perms : List Op → List (List Op)
  | [] => [[]]
  | o :: l => (perms l).flatMap fun p =>
      (List.range (p.length + 1)).map fun k => p.take k ++ o :: p.drop k

/-- The inodes `ops` touch, in order of first appearance. -/
def support (ops : List Op) : List Inode := (ops.map Op.inode).eraseDups

def Tree.toList (t : Tree) (fs : List Inode) : List (Inode × Loc) :=
  fs.filterMap fun f => (t f).map (f, ·)

/-- Follow parents `k` times. -/
def climb (t : List (Inode × Loc)) : Nat → Parent → Parent
  | 0, p => p
  | _ + 1, .root => .root
  | k + 1, .inode f => match (t.find? (·.1 == f)) with
    | some (_, p, _) => climb t k p
    | none => .inode f

def isTreeB (t : List (Inode × Loc)) : Bool :=
  t.all (fun e => climb t (t.length + 1) (.inode e.1) == .root) &&
  t.all (fun e => t.all fun e' => e.2 != e'.2 || e.1 == e'.1)

def specResults (ops : List Op) : List (List (Inode × Loc)) :=
  ((perms ops).filter respects).map (fun l => (run l State.empty).live.toList (support ops)) |>.eraseDups

def specDenote (ops : List Op) : Option (List (Inode × Loc)) :=
  match specResults ops with
  | [t] => if isTreeB t then some t else none
  | _ => none

end Mochi.Tree
