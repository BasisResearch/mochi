import Mochi.Forge.RestDisk
import Mochi.Forge.HeadDiskEq5

/-!
# C16-R-disk S4: the rest of the head line is the site's

`linesStep`'s pass over the kept files gives the head view's lines of those files
(`linesK_eq`); the declarations, obligations and trusted base read only Lean files,
`docs/TCB.md` and the files it names (`declsOf_keep`, `textFacts_keep`, `tcbFiles_keep`); the
holders read only the landings' metas (`holderM_eq`).
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo Mochi.Forge.Site Mochi.Forge.Json

section
variable {st : FState} {H : HeadV} {V : DiskV} {mt : ChangeId → Meta} (K : HeadOK st H V mt)
include K

theorem linesStep_ok (cap capT : Nat) (a : CacheS × Array Search.File) (ha : CacheOK V a.1)
    (fp : Nat × List String) :
    CacheOK V (linesStep H V cap capT a fp).1 ∧
      (linesStep H V cap capT a fp).2 = match (st.headView).fileLines fp.1 with
        | some l => a.2.push (fp.2, l) | none => a.2 := by
  obtain ⟨f, path⟩ := fp
  simp only [linesStep]
  have h1 := fillSteps_ok cap (mainW H (fileKey f)) a.1 ha
  generalize List.foldl (fillStep V cap) a.1 (mainW H (fileKey f)) = c1 at h1 ⊢
  rw [docH_doc K h1 f]
  have h2 : CacheOK V (if capT ≤ c1.tn then clearT c1 else c1) := by
    split
    · exact clearT_ok V c1 h1
    · exact h1
  generalize (if capT ≤ c1.tn then clearT c1 else c1) = c2 at h2 ⊢
  have h3 := fillTs_ok (((srcWith st (Forge.Thin.storeOfT st)).doc f |>.getD []).filterMap
    (Mochi.Disk.ownerOfA V.own) |>.eraseDups) c2 h2
  generalize List.foldl (fillT V) c2 _ = c3 at h3 ⊢
  refine ⟨h3, ?_⟩
  have ht : ∀ x, (txC V c3 x).map (fun b => (x, b.toList)) = st.texts[x]?.map fun b => (x, b.toList) := by
    intro x
    have := txC_text K h3 x
    have e1 : (txC V c3 x).map (fun b => (x, b.toList)) = ((txC V c3 x).map (·.toList)).map (x, ·) := by
      rw [Option.map_map]; rfl
    have e2 : st.texts[x]?.map (fun b => (x, b.toList)) = (st.texts[x]?.map (·.toList)).map (x, ·) := by
      rw [Option.map_map]; rfl
    rw [e1, e2, this]; rfl
  simp only [ht]
  rfl

/-- The lines of the head view's files `fs`, those it can read. -/
def linesOf (st : FState) (fs : List (Nat × List String)) : List Search.File :=
  fs.filterMap fun (f, p) => ((st.headView).fileLines f).map (p, ·)

theorem lines_fold (cap capT : Nat) : ∀ (fs : List (Nat × List String)) (a : CacheS × Array Search.File),
    CacheOK V a.1 →
    CacheOK V (fs.foldl (linesStep H V cap capT) a).1 ∧
      (fs.foldl (linesStep H V cap capT) a).2.toList = a.2.toList ++ linesOf st fs
  | [], a, h => ⟨h, by simp [linesOf]⟩
  | fp :: fs, a, h => by
    obtain ⟨h1, h2⟩ := linesStep_ok K cap capT a h fp
    obtain ⟨r1, r2⟩ := lines_fold cap capT fs _ h1
    refine ⟨r1, ?_⟩
    rw [List.foldl_cons, r2, h2]
    obtain ⟨f, p⟩ := fp
    unfold linesOf
    cases hl : (st.headView).fileLines f <;> simp [hl]

theorem linesK_eq (cap capT : Nat) (fs : List (Nat × List String)) :
    ((fs.foldl (linesStep H V cap capT) ((⟨{}, {}, 0, {}⟩ : CacheS), (#[] : Array Search.File))).2.toList) =
      linesOf st fs := by
  rw [(lines_fold K cap capT fs _ empty_ok).2]; rfl

end

/-- The head view's files are the lines of its live files. -/
theorem fastFiles_eq (st : FState) :
    Search.fastFiles st.headView = linesOf st ((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD []) := by
  have e : (srcWith st (Forge.Thin.storeOfT st)).tree = (st.headView.get treePath).treeOps.toList := rfl
  unfold Search.fastFiles Repo.files linesOf
  rw [e]
  cases h : TreeK.flatten ⟨(st.headView.get treePath).treeOps.toList⟩ <;> simp [h]

theorem linesOf_filter (st : FState) (P : List String → Bool) (fs : List (Nat × List String)) :
    linesOf st (fs.filter fun fp => P fp.2) = (linesOf st fs).filter fun x => P x.1 := by
  induction fs with
  | nil => rfl
  | cons fp fs ih =>
    obtain ⟨f, p⟩ := fp
    unfold linesOf at *
    by_cases hp : P p = true
    · cases h : (st.headView).fileLines f <;> simp [List.filter_cons, h, hp, ih]
    · cases h : (st.headView).fileLines f <;> simp [List.filter_cons, h, hp, ih]

/-! ## The parts read only the kept files -/

theorem decls_keep (P : List String → Bool) (hP : ∀ p, Search.isLeanPath p = true → P p = true)
    (a b : List Search.ChangeRec) (FF : List Search.File) :
    Search.Source.decls ⟨a, FF.filter fun x => P x.1⟩ = Search.Source.decls ⟨b, FF⟩ := by
  unfold Search.Source.decls
  induction FF with
  | nil => rfl
  | cons x FF ih =>
    simp only at ih ⊢
    by_cases hl : Search.isLeanPath x.1 = true
    · simp [List.filter_cons, hl, hP _ hl, ih]
    · by_cases hp : P x.1 = true
      · simp [List.filter_cons, hl, hp, ih]
      · simp [List.filter_cons, hl, hp, ih]

/-- `declsOf` from the declarations alone. -/
def declsOfL (ds : List Search.Decl) : List DeclRow :=
  let fwd := Array.ofFn (n := ds.toArray.size) fun i =>
    Search.Index.usesIn ds.toArray (Search.groupByLast ds.toArray) i
  (List.range ds.length).filterMap fun i => ds[i]?.map fun d =>
    ⟨d, decide (Search.HasSorry d), ((fwd[i]?).getD []).filterMap fun j => ds[j]?.map (·.name)⟩

theorem declsOf_L (s : Search.Source) : declsOf s = declsOfL s.decls := rfl

theorem declsOf_congr (s t : Search.Source) (h : s.decls = t.decls) : declsOf s = declsOf t := by
  rw [declsOf_L, declsOf_L, h]

theorem textFacts_keep (P : List String → Bool) (hP : ∀ p, Search.isLeanPath p = true → P p = true)
    (a b : List Search.ChangeRec) (FF : List Search.File) :
    textFacts ⟨a, FF.filter fun x => P x.1⟩ = textFacts ⟨b, FF⟩ := by
  unfold textFacts
  induction FF with
  | nil => rfl
  | cons x FF ih =>
    simp only at ih ⊢
    by_cases hl : Search.isLeanPath x.1 = true
    · simp [List.filter_cons, hl, hP _ hl, ih]
    · by_cases hp : P x.1 = true
      · simp [List.filter_cons, hl, hp, ih]
      · simp [List.filter_cons, hl, hp, ih]

theorem find_filter {α : Type} (q P : α → Bool) (h : ∀ x, q x = true → P x = true) (l : List α) :
    (l.filter P).find? q = l.find? q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hq : q x = true
    · rw [List.filter_cons_of_pos (h x hq)]; simp [hq]
    · by_cases hp : P x = true
      · rw [List.filter_cons_of_pos hp]; simp [hq, ih]
      · rw [List.filter_cons_of_neg hp]; simp [hq, ih]

theorem tcbFiles_keep (E : List String) (FF : List Search.File)
    (hE' : match FF.find? (·.1 == tcbDoc) with
      | some (_, ls) => E = tcbEntries (ls.map fun (_, b) => lineStr b)
      | none => True) :
    tcbFiles (FF.filter fun x => keepF E x.1) = tcbFiles FF := by
  have hf : (FF.filter fun x => keepF E x.1).find? (·.1 == tcbDoc) = FF.find? (·.1 == tcbDoc) :=
    find_filter _ _ (fun x hx => by simp only [keepF]; simp at hx; simp [hx]) FF
  unfold tcbFiles
  rw [hf]
  cases hfd : FF.find? (·.1 == tcbDoc) with
  | none => rfl
  | some x =>
    obtain ⟨p, ls⟩ := x
    rw [hfd] at hE'
    simp only at hE' ⊢
    rw [← hE']
    congr 1
    simp only [List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro e he
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro y _
    cases hm : tcbMatch e y.1
    · simp
    · simp only [Bool.and_true, keepF]
      have : E.any (tcbMatch · y.1) = true := List.any_eq_true.2 ⟨e, he, hm⟩
      simp [this]

/-- **The kept files' pass is the head view's files, filtered to those kept**, with the entries
of the first `docs/TCB.md` among them. -/
theorem filesK_eq {st : FState} {H : HeadV} {V : DiskV} {mt : ChangeId → Meta} (K : HeadOK st H V mt)
    (cap capT : Nat) (fs : List (Nat × List String)) :
    ∃ E, filesK H V cap capT fs = (linesOf st fs).filter (fun x => keepF E x.1) ∧
      (match (linesOf st fs).find? (·.1 == tcbDoc) with
        | some (_, ls) => E = tcbEntries (ls.map fun (_, b) => lineStr b)
        | none => True) := by
  unfold filesK
  simp only []
  rw [linesK_eq K, linesK_eq K, linesOf_filter st (fun p => p == tcbDoc), linesOf_filter]
  refine ⟨_, rfl, ?_⟩
  rw [List.head?_filter]
  cases (linesOf st fs).find? (·.1 == tcbDoc) with
  | none => trivial
  | some x => obtain ⟨_, ls⟩ := x; rfl

theorem holderM_eq {st : FState} (I : st.Inv) (mt : ChangeId → Meta)
    (hmt : ∀ c ∈ st.main.toList, ∀ o, st.changes[c]? = some o → mt c = o.info) (o : String) :
    holderM (st.main.toList.map mt) o = holder (Forge.Thin.storeOfT st) (mainOf st) o := by
  have hl : ∀ L : List ChangeId, (∀ i ∈ L, i ∈ st.main.toList) →
      (L.filterMap fun i => (Forge.Thin.storeOfT st).find? (·.id == i)).map (·.info) = L.map mt := by
    intro L hL
    induction L with
    | nil => rfl
    | cons i L ih =>
      have hi := hL i (List.mem_cons_self ..)
      obtain ⟨oi, hoi⟩ := some_of_order I ((I.ordMem i).2 (I.mainReg i hi))
      have hf := find_store I hoi st.storeOrder.toList ((I.ordMem i).2 (I.mainReg i hi))
      rw [List.filterMap_cons, show (Forge.Thin.storeOfT st).find? (·.id == i) = some (Forge.Thin.expandT oi) from hf]
      simp only [List.map_cons]
      rw [ih fun j hj => hL j (List.mem_cons_of_mem _ hj), hmt i hi oi hoi]
      rfl
  unfold holderM holder mainOf
  rw [← hl _ fun _ h => h, List.foldl_map]
  rfl

/-! ## The rest of the line, as the site builds it -/

section
open Mochi.Forge.Thin (storeOfT)
open Mochi.Forge.Fast (answerIx ownerIx)

/-- The site's `landings` field (`siteJR`'s). -/
def tlSpec (st : FState) (fl : Option (List (ChangeId × List Flag))) : J :=
  let S := storeOfT st
  let src := srcWith st S
  let M := mainOf st
  let es := depPairs S
  let adj := adjOf es
  let fuel := es.length + 1
  let pm := (files src).map pathMap
  match fl with
    | none => J.null
    | some ls => .arr (ls.map fun (i, fs) =>
      let before := M.takeWhile (· != i)
      let c? := S.find? (·.id == i)
      J.obj [("change", .num i), ("flags", .arr (fs.map flagJ)),
        ("reads", .arr ((c?.map (·.reads)).getD [] |>.map fun p => .str (showKeyIn src pm p))),
        ("stale", match c? with
          | some c => .arr ((staleByP (memQ es c.id (pastF adj fuel c.id)) S before c).map fun (j, ps) =>
              J.obj [("change", .num j), ("paths", .arr (ps.map fun p => .str (showKeyIn src pm p)))])
          | none => .arr [])])

/-- The site's `conflictSides` rows (`siteJR`'s). -/
def sidesSpec (st : FState) : List J :=
  let S := storeOfT st
  let src := srcWith st S
  (conflictFilesOn src).map fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
    ("sides", .arr ((sidesOn st S f).map fun (i, b) => J.obj [("change", .num i),
      ("text", .str (Api.lineText (fun _ => some b) 0))]))]

/-- The site's fields after `landings` (`siteJR`'s), with the sides `sideJ`. -/
def restParts (st : FState) (sideJ : List J) : List (String × J) :=
  let S := storeOfT st
  let rows := declsOf (Search.fastSource st st.headView)
  let declsJ := rows.map fun r => J.obj [("name", nameJ r.decl.name), ("kind", .str r.decl.kind),
    ("path", strsJ r.decl.path), ("line", .num r.decl.line), ("sorry", .bool r.hasSorry),
    ("uses", .arr (r.uses.map nameJ))]
  let obl := (queueOn st S).map fun (k, d, h) => J.obj [("id", .str k), ("decl", .str d.id),
    ("path", strsJ d.path), ("line", .num d.line), ("holder", holderJ h)]
  let prog := (progress rows).map fun (dir, t, o, s) => J.obj [("dir", .str dir), ("theorems", .num t),
    ("other", .num o), ("sorry", .num s)]
  let shell := tcbShell (Search.fastSource st st.headView) rows
  [("conflictSides", .arr sideJ), ("decls", .arr declsJ), ("obligations", .arr obl),
    ("progress", .obj [("dirs", .arr prog), ("shell", .arr shell)])]

/-- The head line after `headSpec`: its last five fields, the closing brace and the newline. -/
def restSpec (st : FState) (tl : J) (sideJ : List J) : String :=
  String.ofList (encStr "landings".toList ++ ':' :: tl.enc ++ encObjTail (restParts st sideJ) ++ ['}', '\n'])

/-- **The site's head line is `headSpec` then `restSpec`.** -/
theorem line_full (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) :
    lineS (setDiffs [] (siteJTH h st fl)) = headSpec st ++ restSpec st (tlSpec st fl) (sidesSpec st) := by
  unfold siteJTH siteJR
  simp only [setDiffs, List.map_cons, List.map_nil]
  simp only [show ("bundle" = "diffs") = False from by decide, show ("history" = "diffs") = False from by decide,
    show ("landings" = "diffs") = False from by decide, show ("conflictSides" = "diffs") = False from by decide,
    show ("decls" = "diffs") = False from by decide, show ("obligations" = "diffs") = False from by decide,
    show ("progress" = "diffs") = False from by decide, if_false, if_true]
  rw [line_split, headSpec_chars]
  have hh : ∀ f, historyOfW (wMap (Forge.Thin.storeOfT st)) (mainOf st) f = historyOf (Forge.Thin.storeOfT st) (mainOf st) f :=
    fun f => by rw [historyOfW_eq, historyOfM_eq]
  simp only [hh]
  rfl

end

/-- **The disk's rest of the line is the site's**, given the landings and the sides. -/
theorem restStrD_eq {st : FState} {H : HeadV} {V : DiskV} {mt : ChangeId → Meta} (K : HeadOK st H V mt)
    (cap capT : Nat) (tl : J) (sideJ : List J) :
    restStrD (filesK H V cap capT ((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD []))
      (H.main.map mt) tl sideJ = restSpec st tl sideJ := by
  obtain ⟨E, hF, hE⟩ := filesK_eq K cap capT ((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD [])
  rw [hF, K.main]
  have hFF := fastFiles_eq st
  generalize linesOf st ((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD []) = FF at hFF hE
  have hlean : ∀ p, Search.isLeanPath p = true → keepF E p = true := fun p hp => by simp [keepF, hp]
  have hsrc : Search.fastSource st st.headView = ⟨Search.fastChanges st, FF⟩ := by
    rw [← hFF]; rfl
  have hd : declsOf ⟨[], FF.filter fun x => keepF E x.1⟩ = declsOf (Search.fastSource st st.headView) := by
    rw [hsrc]; exact declsOf_congr _ _ (decls_keep _ hlean _ _ FF)
  have ht : textFacts ⟨[], FF.filter fun x => keepF E x.1⟩ = textFacts (Search.fastSource st st.headView) := by
    rw [hsrc]; exact textFacts_keep _ hlean _ _ FF
  have hs : ∀ rows, tcbShell ⟨[], FF.filter fun x => keepF E x.1⟩ rows = tcbShell (Search.fastSource st st.headView) rows := by
    intro rows; rw [hsrc]; unfold tcbShell; simp only []; rw [tcbFiles_keep E FF hE]
  have hq : queueOn st (Forge.Thin.storeOfT st) = (Agent.obligations (textFacts (Search.fastSource st st.headView))).map
      fun (k, d) => (k, d, holder (Forge.Thin.storeOfT st) (mainOf st) k) := rfl
  unfold restStrD restSpec restParts
  simp only []
  rw [hd, ht, hs, hq, List.map_map]
  have hh : ∀ k, holderM (st.main.toList.map mt) k = holder (Forge.Thin.storeOfT st) (mainOf st) k :=
    holderM_eq K.inv mt K.mt
  simp only [hh, encF_empty]
  rw [show ("\"landings\":" : String) = String.ofList (encStr "landings".toList ++ [':']) from by decide,
    show (",\"conflictSides\":" : String) = String.ofList (',' :: encStr "conflictSides".toList ++ [':']) from by decide,
    show (",\"decls\":" : String) = String.ofList (',' :: encStr "decls".toList ++ [':']) from by decide,
    show (",\"obligations\":" : String) = String.ofList (',' :: encStr "obligations".toList ++ [':']) from by decide,
    show (",\"progress\":" : String) = String.ofList (',' :: encStr "progress".toList ++ [':']) from by decide,
    show ("}\n" : String) = String.ofList ['}', '\n'] from by decide]
  simp only [← String.ofList_append]
  congr 1
  simp only [encObjTail, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-! ## The whole head line -/

theorem sidesSpec_nil {st : FState} (h : (Api.conflictsOut (srcWith st (Forge.Thin.storeOfT st))).isEmpty = true) :
    sidesSpec st = [] := by
  unfold sidesSpec conflictFilesOn
  unfold Api.conflictsOut at h
  simp only [List.isEmpty_iff, List.map_eq_nil_iff] at h
  simp [h]

theorem headAll_eq {st : FState} {H : HeadV} {V : DiskV} {X : HeadIn} (K : HeadOK st H V X.mt)
    (JI : InOK st H X) (cap capT : Nat) (tl : J) :
    headAll H V X cap capT tl =
      if (Api.conflictsOut (srcWith st (Forge.Thin.storeOfT st))).isEmpty then
        some (headSpec st ++ restSpec st tl []) else none := by
  have hT : (TreeK.flatten ⟨treeH H⟩).map (liveFiles (treeH H)) = Repo.files (srcWith st (Forge.Thin.storeOfT st)) := by
    rw [← files_treeH K (srcWith st (Forge.Thin.storeOfT st)) rfl (fun _ => none)]
    unfold Repo.files
    cases TreeK.flatten ⟨treeH H⟩ <;> rfl
  have hsplit : headAll H V X cap capT tl =
      let fsO := (TreeK.flatten ⟨treeH H⟩).map (liveFiles (treeH H))
      let A := (fsO.getD []).foldl (fileStep H V X.mt cap capT) ⟨⟨{}, {}, 0, {}⟩, {}, #[]⟩
      if (confD H X fsO A.clean).isEmpty then
        some (headStrD H V X cap capT ++ restStrD (filesK H V cap capT (fsO.getD [])) (H.main.map X.mt) tl [])
      else none := rfl
  rw [hsplit]
  simp only []
  rw [hT, headStrD_eq K JI, restStrD_eq K cap capT tl []]
  obtain ⟨_, _, hcl⟩ := files_fold K cap capT ((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD [])
    ⟨⟨{}, {}, 0, {}⟩, {}, #[]⟩ empty_ok
  dsimp only at hcl
  rw [hcl, confD_eq K X JI.nid JI.wkeys]

/-- **`headAll` prints `site --lines`' head line** when no live file is conflicted, given the
site's landings. -/
theorem headAll_line {st : FState} {H : HeadV} {V : DiskV} {X : HeadIn} (K : HeadOK st H V X.mt)
    (JI : InOK st H X) (cap capT : Nat) (h : DiffL → DiffL) (fl : Option (List (ChangeId × List Flag)))
    (s : String) (hs : headAll H V X cap capT (tlSpec st fl) = some s) :
    s = lineS (setDiffs [] (siteJTH h st fl)) := by
  rw [headAll_eq K JI] at hs
  split at hs
  · rename_i hc
    cases hs
    rw [line_full, sidesSpec_nil hc]
  · cases hs

end Mochi.Forge.HeadRun
