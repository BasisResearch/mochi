import Mochi.Foot.ForgeAllRead

namespace Mochi.Foot.OwnerSlim
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
  Mochi.Forge Mochi.Forge.Repo

/-- Provenance carries no operation bodies or dependencies. -/
def summary (c : Change Mochi.Impl.R) : Change Mochi.Impl.R :=
  {id := c.id, deps := [], edits := [], reads := [], info := c.info}

def add (m : Fast.OwnerIx) (c : Change Mochi.Impl.R) : Fast.OwnerIx :=
  OwnerLinear.addKeys (summary c) (OwnerLinear.ins c) m

theorem add_get (m : Fast.OwnerIx) (c : Change Mochi.Impl.R) (k : Path × Nat) :
    (add m c)[k]? = (m[k]?).or (if k ∈ Fast.insKeys c then some (summary c) else none) := by
  simp only [add,OwnerLinear.addKeys_get,OwnerLinear.mem_ins c k.1 k.2]

theorem fold_get (L : List (Change Mochi.Impl.R)) (k : Path × Nat) (m : Fast.OwnerIx) :
    (L.foldl add m)[k]? =
      (m[k]?).or ((L.find? fun c => decide (k ∈ Fast.insKeys c)).map summary) := by
  induction L generalizing m with
  | nil => simp
  | cons c L ih =>
    rw [List.foldl_cons,ih,add_get,List.find?_cons]
    by_cases hk : k ∈ Fast.insKeys c
    · simp only [hk,↓reduceIte,decide_true,Option.map_some]
      cases m[k]? <;> rfl
    · simp only [hk,↓reduceIte,decide_false]
      cases m[k]? <;> rfl

def scan (R : Rd) (main : Std.HashSet Nat) (ids : List Nat) (m : Fast.OwnerIx) : Fast.OwnerIx :=
  ids.foldl (fun out i => match R.obj i with
    | none => out
    | some o => if main.contains o.id then add out (Thin.expandT o) else out) m

theorem scan_eq (R : Rd) (main : Std.HashSet Nat) (ids : List Nat) (m : Fast.OwnerIx) :
    scan R main ids m =
      (((ids.filterMap fun i => (R.obj i).map Thin.expandT).filter fun c => main.contains c.id).foldl add m) := by
  induction ids generalizing m with
  | nil => rfl
  | cons i ids ih =>
    simp only [scan,List.foldl_cons,List.filterMap_cons]
    cases ho : R.obj i with
    | none => simpa only [scan,ho,Option.map_none,List.filter_cons,List.filter_nil,List.nil_append] using ih m
    | some o =>
      simp only [ho,Option.map_some,List.filter_cons,Thin.expandT]
      split <;> simpa only [scan,Thin.expandT,List.foldl_cons] using ih _

def build (R : Rd) : Fast.OwnerIx := scan R (Std.HashSet.ofList R.main.toList) R.storeOrder.toList {}

theorem build_get (R : Rd) (p : Path) (x : Nat) :
    (build R)[(p,x)]? = (Repo.owner (ForgeRead.source R) p x).map summary := by
  rw [build,scan_eq,fold_get]
  simp only [Std.HashMap.getElem?_empty,Option.none_or]
  unfold Repo.owner Repo.Src.landed ForgeRead.source ReplyRd.src ReplyRd.store
  simp only [LogF.contains_ofList_iff]
  congr 2
  funext c
  rw [Bool.eq_iff_iff,decide_eq_true_iff,Fast.mem_insKeys]

def ownedSummary (xs : List (Nat × Change Mochi.Impl.R)) : List (Nat × Change Mochi.Impl.R) :=
  xs.map fun (x,c) => (x,summary c)

theorem group_eq (xs : List (Nat × Change Mochi.Impl.R)) :
    Repo.group (ownedSummary xs) = Repo.group xs := by
  induction xs with
  | nil => rfl
  | cons xc xs ih =>
    obtain ⟨x,c⟩ := xc
    simp only [ownedSummary,List.map_cons,Repo.group] at ih ⊢
    rw [ih]
    cases Repo.group xs <;> rfl

theorem owned_eq (R : Rd) (p : Path) (d : List Nat) :
    d.mapM (fun x => ((build R)[(p,x)]?).map (x,·)) =
      (d.mapM fun x => (Repo.owner (ForgeRead.source R) p x).map (x,·)).map ownedSummary := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    rw [List.mapM_cons,List.mapM_cons,ih,build_get]
    cases Repo.owner (ForgeRead.source R) p x <;>
      cases d.mapM (fun x => (Repo.owner (ForgeRead.source R) p x).map (x,·)) <;> rfl

theorem blame_eq (R : Rd) (doc : Nat → Option Lines.Doc) (f : Nat) :
    Fast.blameIx {ReplyRd.src R [] with doc} (build R) f =
      Repo.blame {ForgeRead.source R with doc} f := by
  unfold Fast.blameIx Repo.blame
  dsimp only
  change (do let d ← doc f
             let owned ← d.mapM fun x => ((build R)[(fileKey f,x)]?).map (x,·)
             pure (Repo.group owned)) =
    (do let d ← doc f
        let owned ← d.mapM fun x => (Repo.owner (ForgeRead.source R) (fileKey f) x).map (x,·)
        pure (Repo.group owned))
  cases hd : doc f with
  | none => simp only [hd,Bind.bind,Option.bind]
  | some d =>
    simp only [hd,Bind.bind,Option.bind]
    rw [owned_eq]
    cases d.mapM (fun x => (Repo.owner (ForgeRead.source R) (fileKey f) x).map (x,·)) <;>
      simp only [Option.map_some,Option.map_none,group_eq] <;> rfl

#print axioms build_get
#print axioms group_eq
#print axioms blame_eq

def conflicts (R : Rd) (doc : Nat → Option Lines.Doc) : List Nat :=
  let src := ReplyRd.src R []
  match Repo.files src with
  | some fs => (LiveConflicts.listed (RefreshRd.nidRead R) (fs.map (·.1))).filter fun f => (doc f).isNone
  | none => BlameF.rangeFilter (fun f => (doc f).isNone) (RefreshRd.nidRead R) []

theorem conflicts_eq (R : Rd) (doc : Nat → Option Lines.Doc) :
    conflicts R doc = Repo.conflicts {ForgeRead.source R with doc} := by
  rw [←LiveConflicts.conflicts_eq]
  unfold conflicts LiveConflicts.conflicts LiveConflicts.fromFiles
  rw [LiveConflicts.bound_eq,RefreshRd.nidRead_eq]
  simp only [BlameF.rangeFilter_eq,List.append_nil]
  rfl

theorem blames_eq (R : Rd) (doc : Nat → Option Lines.Doc) :
    Fast.blamesIx {ReplyRd.src R [] with doc} (build R) =
      Api.blamesOut {ForgeRead.source R with doc} := by
  unfold Fast.blamesIx Api.blamesOut
  simp only [blame_eq]
  rfl

def search (R : Rd) (doc : Nat → Option Lines.Doc) (needle : String) : List Views.Hit :=
  Views.searchLines {ReplyRd.src R [] with doc} (fun p x => (build R)[(p,x)]?) needle

theorem search_eq (R : Rd) (doc : Nat → Option Lines.Doc) (needle : String) :
    search R doc needle = Views.searchLines {ForgeRead.source R with doc}
      (Repo.owner {ForgeRead.source R with doc}) needle := by
  unfold search Views.searchLines
  change List.flatMap _ ((Repo.files (ReplyRd.src R [])).getD []) =
    List.flatMap _ ((Repo.files (ReplyRd.src R [])).getD [])
  apply Mochi.Impl.Agent.flatMap_congr'
  intro fp _
  unfold Views.fileHits
  dsimp only
  cases hd : doc fp.1 with
  | none => rfl
  | some d =>
    apply Mochi.Impl.Agent.filterMap_congr'
    intro x _
    change (if Views.occurs needle (Views.lineText (ReplyRd.src R []).text x) then
      ((build R)[(fileKey fp.1,x)]?).map (fun c => (⟨fp.1,fp.2,x,c.id⟩ : Views.Hit)) else none) =
      (if Views.occurs needle (Views.lineText (ReplyRd.src R []).text x) then
        (Repo.owner (ForgeRead.source R) (fileKey fp.1) x).map
          (fun c => (⟨fp.1,fp.2,x,c.id⟩ : Views.Hit)) else none)
    split
    · rw [build_get]
      cases Repo.owner (ForgeRead.source R) (fileKey fp.1) x <;> rfl
    · rfl

def answerFrom (R : Rd) (doc : Nat → Option Lines.Doc) : Api.Query → Wire.Answer
  | .conflicts =>
    .conflicts ((conflicts R doc).map fun f => (f,Api.pathOf (ReplyRd.src R []) f))
  | .blame q =>
    let src := {ReplyRd.src R [] with doc}
    match Api.resolve src q with
    | none => .noFile q
    | some f => .blame q f ((Fast.blameIx src (build R) f).map (·.map (Api.hunkOut src.text)))
  | .bundle =>
    let src := DocMemo.source {ReplyRd.src R [] with doc}
    .bundle (RowsRead.rows R) (Api.filesOut src)
      ((conflicts R src.doc).map fun f => (f,Api.pathOf src f))
      (Fast.blamesIx src (build R)) (Api.dirsOutF src)
  | .search n =>
    let src := {ReplyRd.src R [] with doc}
    .search n (Views.searchPaths src n) ((search R doc n).map (Api.hitOut src))
  | q => ForgeAllRead.answerFrom R doc q

theorem answerFrom_eq (R : Rd) (doc : Nat → Option Lines.Doc) (q : Api.Query) :
    answerFrom R doc q = ForgeAllRead.answerFrom R doc q := by
  cases q <;> try rfl
  case conflicts =>
    simp only [answerFrom,ForgeAllRead.answerFrom,LiveConflicts.conflicts_eq,conflicts_eq]
    rfl
  case blame q =>
    simp only [answerFrom,ForgeAllRead.answerFrom,ForgeRead.answerFrom,ForgeRead.answer_eq,
      Api.answer,blame_eq]
    rfl
  case bundle =>
    simp only [answerFrom,ForgeAllRead.answerFrom,ForgeRead.answerFrom,DocMemo.source_eq]
    congr 1
    · rw [RowsRead.rows_eq,RowsRead.rowsSource_eq]; rfl
    · rw [conflicts_eq,ForgeRead.conflictsOutFast_eq]; rfl
    · rw [blames_eq]
      simp only [Fast.blamesIx,Api.blamesOut,OwnerLinear.blameIx_eq]
  case search n =>
    simp only [answerFrom,ForgeAllRead.answerFrom,ForgeRead.answerFrom,ForgeRead.answer_eq,
      Api.answer,search_eq]
    rfl

#print axioms conflicts_eq
#print axioms blames_eq
#print axioms search_eq
#print axioms answerFrom_eq
end Mochi.Foot.OwnerSlim
