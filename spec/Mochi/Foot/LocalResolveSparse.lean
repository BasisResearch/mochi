import Mochi.Foot.ResolveSelected
import Mochi.Hot.LiveConflicts

namespace Mochi.Foot.LocalResolveSparse
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
set_option maxHeartbeats 2000000

def changes (ids : List String) (S : List (Change R)) (rows : List (ChangeId × List Flag)) : List (Change R) :=
  rows.filterMap fun (i,_) => if ids.contains s!"L{i}" then S.find? (·.id == i) else none

def wanted (ids : List String) (S : List (Change R)) (rows : List (ChangeId × List Flag)) : Nat → Bool :=
  let named := Std.HashSet.ofList ids
  let ws := Std.HashSet.ofList ((changes ids S rows).flatMap (·.writes))
  fun f => named.contains s!"F{f}" || ws.contains (fileKey f)

structure WantKeys where
  named : Std.HashSet String
  writes : Std.HashSet Path

@[noinline] def prepare (ids : List String) (S : List (Change R)) (rows : List (ChangeId × List Flag)) : WantKeys :=
  ⟨Std.HashSet.ofList ids,Std.HashSet.ofList ((changes ids S rows).flatMap (·.writes))⟩

def query (w : WantKeys) (f : Nat) : Bool :=
  w.named.contains s!"F{f}" || w.writes.contains (fileKey f)

theorem query_eq (ids S rows) : query (prepare ids S rows) = wanted ids S rows := rfl

def Needed (ids : List String) (S : List (Change R)) (rows : List (ChangeId × List Flag))
    (want : Nat → Bool) : Prop :=
  (∀ f, ids.contains s!"F{f}" = true → want f = true) ∧
  (∀ i fs c, (i,fs) ∈ rows → ids.contains s!"L{i}" = true →
    S.find? (·.id == i) = some c → ∀ f, fileKey f ∈ c.writes → want f = true)

theorem wanted_needed (ids S rows) : Needed ids S rows (wanted ids S rows) := by
  constructor
  · intro f hf
    simp only [wanted,Bool.or_eq_true]
    exact .inl (by simpa using hf)
  · intro i fs c hr hi hc f hw
    have hm : c ∈ changes ids S rows := by
      apply List.mem_filterMap.mpr
      exact ⟨(i,fs),hr,by simp only [hi,ite_true,hc]⟩
    have hk : fileKey f ∈ (changes ids S rows).flatMap (·.writes) :=
      List.mem_flatMap.mpr ⟨c,hm,hw⟩
    simp only [wanted,Bool.or_eq_true]
    exact .inr (by simpa using hk)

def conflicts (want : Nat → Bool) (src : Repo.Src) (fo : Option (List (Nat × List String))) : List Nat :=
  match fo with
  | some fs =>
    (LiveConflicts.listed (LiveConflicts.bound src.store) (fs.map (·.1))).filter
      fun f => want f && (src.doc f).isNone
  | none => (Repo.conflictedInodes src).filter want

theorem conflicts_eq (want src fo) :
    conflicts want src fo = (LiveConflicts.fromFiles src fo).filter want := by
  cases fo with
  | none => rfl
  | some fs =>
    simp only [conflicts,LiveConflicts.fromFiles,List.filter_filter]

theorem path_filter {α : Type} (want : Nat → Bool) (get : Nat → Option α) : ∀ xs : List Nat,
    (xs.filter want).filterMap (fun f => (get f).map (f,·)) =
      (xs.filterMap fun f => (get f).map (f,·)).filter (fun x => want x.1) := by
  intro xs
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    cases hw : want f <;> cases hg : get f <;>
      simp only [List.filter_cons,hw,hg,ite_true,ite_false,List.filterMap_cons,
        Option.map_none,Option.map_some,List.filterMap_nil,Bool.false_eq_true,Bool.true_eq,ih]

def files (want : Nat → Bool) (src : Repo.Src) (fo : Option (List (Nat × List String))) : List (Nat × List String) :=
  let cs := conflicts want src fo
  cs.filterMap (fun f => (pathOfQ fo f).map (f,·)) ++
  match fo with
  | some _ => []
  | none =>
    let t := lenientTree src.tree
    cs.filterMap fun f => (Mochi.Impl.pathOf t (t.length + 1) (.inode f)).map (f,·)

theorem files_eq (want src) :
    files want src (Repo.files src) =
      (RefreshRd.conflictFilesFast src ++ RefreshRd.conflictFilesLenientFast src).filter (fun x => want x.1) := by
  unfold files
  dsimp only
  have hcs : LiveConflicts.fromFiles src (Repo.files src) = RefreshRd.conflictsFast src :=
    (LiveConflicts.conflicts_eq src).trans (RefreshRd.conflictsFast_eq src).symm
  rw [conflicts_eq,hcs,path_filter]
  simp only [
    RefreshRd.conflictFilesFast,RefreshRd.conflictFilesLenientFast,List.filter_append,← pathOfQ_eq]
  cases hf : Repo.files src with
  | some fs => simp only [List.filter_nil,List.append_nil]
  | none => rw [path_filter]

theorem filter_absorb {α : Type} (p q : α → Bool) (h : ∀ x, q x = true → p x = true)
    (xs : List α) : (xs.filter p).filter q = xs.filter q := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  cases hq : q x with
  | false => simp [hq]
  | true => simp [hq,h x hq]

theorem any_absorb {α : Type} (p q : α → Bool) (h : ∀ x, q x = true → p x = true)
    (xs : List α) : (xs.filter p).any q = xs.any q := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  simp only [List.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,_⟩,hq⟩; exact ⟨x,hx,hq⟩
  · rintro ⟨x,hx,hq⟩; exact ⟨x,⟨hx,h x hq⟩,hq⟩

theorem landing_filter (want : Nat → Bool) (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId)) (S : List (Change R))
    (M : List Nat) (H : List ResolveItems.CachedChange) (tc : List Nat) (i : Nat) (fs : List Flag)
    (hw : ∀ c, S.find? (·.id == i) = some c → ∀ f, fileKey f ∈ c.writes → want f = true) :
    ResolveItems.landingPrepared src fo (cf.filter fun x => want x.1) dr S M H tc i fs =
      ResolveItems.landingPrepared src fo cf dr S M H tc i fs := by
  unfold ResolveItems.landingPrepared
  cases hc : S.find? (·.id == i) with
  | none => rfl
  | some c =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    have ht (x : Nat × List String) (hx : (Std.HashSet.ofList c.writes).contains (fileKey x.1) = true) :
        want x.1 = true := hw c hc x.1 (by simpa using hx)
    rw [any_absorb _ _ ht cf]
    simp only [ResolveItems.openCached,filter_absorb _ _ ht cf]

theorem filterMap_guard {α β : Type} (p : α → Bool) (g : α → Option β) :
    ∀ xs : List α, (xs.filter p).filterMap g =
      xs.filterMap (fun x => if p x then g x else none)
  | [] => rfl
  | x::xs => by
    cases h : p x <;> simp only [List.filter_cons,h,ite_true,ite_false,
      List.filterMap_cons,filterMap_guard p g xs,Bool.false_eq_true,Bool.true_eq]

-- Delay metadata until a requested inode is actually gone. Live or unrelated
-- files never force the all-change removal/settlement metadata.
def dropped (want : Nat → Bool) (src : Repo.Src) : List (Nat × List ChangeId) :=
  let facts := Thunk.mk fun _ => (landedF src).map readMeta
  ((writtenInodesF src want).filter (gone src)).filterMap fun f =>
    match readDroppedByCached src facts.get f with
    | [] => none
    | cs@(_::_) => some (f,cs)

theorem dropped_eq (want : Nat → Bool) (src : Repo.Src) :
    dropped want src = (readDropped src).filter (fun x => want x.1) := by
  let get := fun f => if gone src f then match readDroppedBy src f with
    | [] => none
    | cs@(_::_) => some cs
    else none
  have left : dropped want src =
      (writtenInodesF src want).filterMap (fun f => (get f).map (f,·)) := by
    simp only [dropped,Thunk.get,readDroppedByCached_eq,filterMap_guard]
    congr 1
    funext f
    dsimp only [get]
    cases gone src f <;> cases readDroppedBy src f <;> rfl
  have right : readDropped src =
      (writtenInodesF src (fun _ => true)).filterMap (fun f => (get f).map (f,·)) := by
    unfold readDropped
    congr 1
    funext f
    dsimp only [get]
    cases gone src f <;> cases readDroppedBy src f <;> rfl
  have hw : writtenInodesF src want = (writtenInodesF src (fun _ => true)).filter want := by
    rw [←writtenInodesF_eq,←writtenInodesF_eq]
    simp
  rw [left,right,hw,path_filter]

theorem landing_dropped_filter (want : Nat → Bool) (src : Repo.Src)
    (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (M : List Nat)
    (H : List ResolveItems.CachedChange) (tc : List Nat) (i : Nat) (fs : List Flag)
    (hw : ∀ c, S.find? (·.id == i) = some c → ∀ f, fileKey f ∈ c.writes → want f = true) :
    ResolveItems.landingPrepared src fo cf (dr.filter fun x => want x.1) S M H tc i fs =
      ResolveItems.landingPrepared src fo cf dr S M H tc i fs := by
  unfold ResolveItems.landingPrepared
  cases hc : S.find? (·.id == i) with
  | none => rfl
  | some c =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    have ht (x : Nat × List ChangeId)
        (hx : ((Std.HashSet.ofList c.writes).contains (fileKey x.1) && x.2.contains c.id) = true) :
        want x.1 = true := by
      simp only [Bool.and_eq_true] at hx
      exact hw c hc x.1 (by simpa using hx.1)
    rw [any_absorb _ _ ht dr]
    simp only [ResolveItems.openCached,filter_absorb _ _ ht dr]

theorem selected_dropped_filter (ids : List String) (want : Nat → Bool)
    (hw : ∀ f, ids.contains s!"F{f}" = true → want f = true) (dr : List (Nat × List ChangeId))
    (get : Nat × List ChangeId → Item) :
    ResolveNamed.selected ids (fun x : Nat × List ChangeId => s!"F{x.1}") get
      (dr.filter fun x => want x.1) =
    ResolveNamed.selected ids (fun x : Nat × List ChangeId => s!"F{x.1}") get dr := by
  unfold ResolveNamed.selected
  rw [filter_absorb (fun x : Nat × List ChangeId => want x.1)
    (fun x => ids.contains s!"F{x.1}") (fun x hx => hw x.1 hx)]

theorem stale_empty (H : List ResolveItems.CachedChange) (es : List (Nat × Nat))
    (n : Nat) (M : List ChangeId) (c : Change R) (hc : c.reads = []) :
    ResolveItems.staleCached H es n M c = [] := by
  unfold ResolveItems.staleCached
  apply List.filterMap_eq_nil_iff.2
  intro x hx
  split <;> simp [hc]

def staleLazy (H : Thunk (List ResolveItems.CachedChange)) (es : List (Nat × Nat))
    (n : Nat) (M : List ChangeId) (c : Change R) : List (ChangeId × List Path) :=
  match c.reads with
  | [] => []
  | _::_ => ResolveItems.staleCached H.get es n M c

theorem staleLazy_eq (H : Thunk (List ResolveItems.CachedChange)) (es : List (Nat × Nat))
    (n : Nat) (M : List ChangeId) (c : Change R) :
    staleLazy H es n M c = ResolveItems.staleCached H.get es n M c := by
  cases hr : c.reads with
  | nil =>
    simp only [staleLazy,hr]
    exact (stale_empty H.get es n M c hr).symm
  | cons p ps => simp only [staleLazy,hr]

def landingLazy (src : Repo.Src) (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change R)) (M : List ChangeId)
    (H : Thunk (List ResolveItems.CachedChange)) (tc : List Nat) (i : ChangeId) (fs : List Flag) : Option Item := do
  let c ← S.find? (·.id == i)
  let W := Std.HashSet.ofList c.writes
  let wit := staleLazy H (depPairs S) (S.length + 1) (M.takeWhile (· != i)) c
  let res := if Flag.stale ∈ fs then ResolveItems.resolved src fo S M c wit else none
  let staleOpen := Flag.stale ∈ fs && res.isNone
  let confOpen := Flag.conflicted ∈ fs && (cf.any (fun (f, _) => W.contains (fileKey f)) ||
    dr.any (fun (f, cs) => W.contains (fileKey f) && cs.contains c.id) ||
    (W.contains treePath && !tc.isEmpty))
  let isOpen := staleOpen || confOpen
  let ob := ResolveItems.openCached fs staleOpen cf dr tc c W
  pure ⟨s!"L{i}", isOpen,
    .obj [("id", .str s!"L{i}"), ("kind", .str "landing"), ("change", .num i),
      ("workspace", .str c.info.agent), ("flags", .arr (fs.map fun f => .str (flagName f))),
      ("stale", staleJQ src fo S wit), ("open", .bool isOpen),
      ("resolved_by", match res with | some r => .num r | none => .null), ("open_by", .arr (ob.map .str))],
    [s!"L{i} flagged: {changeLabel S i}: {showFlags fs}; " ++
      (if isOpen then "open" else match res with | some r => s!"resolved by change {r}" | none => "resolved")] ++
    openByLine i ob ++
    wit.map fun (j, qs) => s!"  stale: {changeLabel S j} wrote {", ".intercalate (qs.map (showKeyQ src fo))} unseen"⟩

theorem landingLazy_eq (src : Repo.Src) (fo : Option (List (Nat × List String)))
    (cf : List (Nat × List String)) (dr : List (Nat × List ChangeId))
    (S : List (Change R)) (M : List ChangeId) (H : Thunk (List ResolveItems.CachedChange))
    (tc : List Nat) (i : ChangeId) (fs : List Flag) :
    landingLazy src fo cf dr S M H tc i fs =
      ResolveItems.landingPrepared src fo cf dr S M H.get tc i fs := by
  unfold landingLazy ResolveItems.landingPrepared
  simp only [staleLazy_eq]
  rfl

def items (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let S := readStore R
  let src := readSource R S
  let M := R.main.toList
  let fo := Repo.files src
  let H := Thunk.mk fun _ => ResolveItems.cacheChanges S
  let want := prepare ids S rows
  let cf := files (query want) src fo
  let dr := dropped (query want) src
  .ok (ResolveNamed.selected ids (fun x : Nat × List String => s!"F{x.1}") (fun (f,p) => fileItem f p) cf ++
    ResolveNamed.selected ids (fun f => s!"F{f}") (treeItem src) (treeConflicts src.tree).eraseDups ++
    ResolveNamed.selected ids (fun x : Nat × List ChangeId => s!"F{x.1}") (fun (f,cs) => droppedItem src f cs) dr ++
    (rows.filter fun (i,_) => ids.contains s!"L{i}").filterMap fun (i,fs) =>
      landingLazy src fo cf dr S M H (treeConflicts src.tree) i fs)

theorem selected_filter (ids : List String) (want : Nat → Bool) (hw : ∀ f, ids.contains s!"F{f}" = true → want f = true)
    (cf : List (Nat × List String)) :
    ResolveNamed.selected ids (fun x : Nat × List String => s!"F{x.1}") (fun (f,p) => fileItem f p)
      (cf.filter fun x => want x.1) =
    ResolveNamed.selected ids (fun x : Nat × List String => s!"F{x.1}") (fun (f,p) => fileItem f p) cf := by
  unfold ResolveNamed.selected
  rw [filter_absorb (fun x : Nat × List String => want x.1)
    (fun x => ids.contains s!"F{x.1}") (fun x hx => hw x.1 hx)]

theorem filterMap_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x, x ∈ xs → f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem items_eq (ids : List String) (R : Rd) (rows : List (ChangeId × List Flag)) :
    items ids R rows = ResolveSelected.items ids R rows := by
  unfold items ResolveSelected.items
  dsimp only
  simp only [landingLazy_eq,Thunk.get]
  rw [query_eq,files_eq,dropped_eq,selected_filter ids _ (wanted_needed ids (readStore R) rows).1,
    selected_dropped_filter ids _ (wanted_needed ids (readStore R) rows).1]
  congr 2
  apply filterMap_congr
  intro x hx
  obtain ⟨i,fs⟩ := x
  have hr := List.mem_filter.mp hx
  have needed := fun c hc f hf =>
    (wanted_needed ids (readStore R) rows).2 i fs c hr.1 hr.2 hc f hf
  exact (landing_filter _ _ _ _ _ _ _ _ _ i fs needed).trans
    (landing_dropped_filter _ _ _ _ _ _ _ _ _ i fs needed)

def extra (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String)
    (ids : List String) (c : Change Mochi.Impl.R) (_r : Report) :
    List Action × List (String × Json.J) × Nat :=
  resolveExtraOf now ws ids (items ids R rows) c

theorem extra_eq (R rows now ws ids c r) :
    extra R rows now ws ids c r = ResolveSelected.extra R rows now ws ids c r := by
  unfold extra ResolveSelected.extra
  rw [items_eq]

def callback (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) : Rd → PreviewRd.ReadExtra :=
  fun A c r =>
    let inner := extra A (rows ++ rowOf R.nextChange r.flags) inp.now ws ids
    let fields := ResolveRd.fieldsRead A inp files json fc un mg inner
    withBuildReads json gr (PreviewRd.extraOf fields) default [] c r

theorem callback_eq (R rows inp files json ws ids gr fc un mg) :
    callback R rows inp files json ws ids gr fc un mg =
      ResolveSelected.callback R rows inp files json ws ids gr fc un mg := by
  unfold callback ResolveSelected.callback
  simp only [show extra = ResolveSelected.extra by
    funext R rows now ws ids c r; exact extra_eq R rows now ws ids c r]

#print axioms query_eq
#print axioms items_eq
#print axioms callback_eq
end Mochi.Foot.LocalResolveSparse
