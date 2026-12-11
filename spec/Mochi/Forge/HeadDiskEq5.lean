import Mochi.Forge.HeadDiskEq4
import Mochi.Forge.SiteLines

/-!
# C16-R-disk S2: the site's head line starts with `headSpec`

`site --lines` prints first `lineS (setDiffs [] (siteJTH h st fl))`; it begins with `headSpec st`
(the bundle, the history, and the emptied diffs).
-/

namespace Mochi.Forge.HeadRun

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge.Repo Mochi.Forge.Site Mochi.Forge.Json

theorem encF_empty (j : J) : encF j "" = String.ofList j.enc := by
  rw [encF_eq, encS_eq, String.empty_append]

theorem ofList_cons (c : Char) (l : List Char) : String.ofList (c :: l) = String.ofList [c] ++ String.ofList l := by
  rw [← String.ofList_append]; rfl

theorem tail_enc : ∀ (x : J) (xs : List J),
    String.ofList (x.enc ++ encTail xs) = ",".intercalate ((x :: xs).map fun j => String.ofList j.enc)
  | x, [] => by simp [encTail]
  | x, y :: ys => by
    have ih := tail_enc y ys
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, String.intercalate_cons_cons, ← ih]
    show String.ofList (x.enc ++ (',' :: (y.enc ++ encTail ys))) = _
    rw [String.ofList_append, ofList_cons, show String.ofList [','] = "," from by decide, String.append_assoc]

theorem arr_enc (l : List J) :
    String.ofList (J.arr l).enc = "[" ++ ",".intercalate (l.map fun j => String.ofList j.enc) ++ "]" := by
  cases l with
  | nil => decide
  | cons x xs =>
    rw [← tail_enc]
    show String.ofList ('[' :: ((x.enc ++ encTail xs) ++ [']'])) = _
    rw [ofList_cons, String.ofList_append, show String.ofList ['['] = "[" from by decide,
      show String.ofList [']'] = "]" from by decide, String.append_assoc]

theorem arr_enc' (l : List J) (r : String) :
    "[" ++ (",".intercalate (l.map fun j => String.ofList j.enc) ++ ("]" ++ r)) = String.ofList (J.arr l).enc ++ r := by
  rw [arr_enc]; simp only [String.append_assoc]

/-- The site's bundle, as `Wire.toJ` gives it. -/
theorem bundle_eq (src : Src) :
    Wire.toJ (Fast.answerIx src (Fast.ownerIx src) .bundle) =
      .obj [("changes", .arr ((Repo.changes src).map Wire.changeJ)),
        ("files", Wire.optJ (fun fs => .arr (fs.map Wire.fileJ)) (Mochi.Forge.Api.filesOut src)),
        ("conflicts", .arr ((Mochi.Forge.Api.conflictsOut src).map Wire.conflictJ)),
        ("blames", .arr ((Mochi.Forge.Api.blamesOut src).map Wire.blameJ)),
        ("dirs", .arr ((Mochi.Forge.Api.dirsOut src).map Wire.dirJ))] := by
  rw [Fast.answerIx_eq]; rfl

/-- **`headSpec` is the encoding of the line's first three fields.** -/
theorem headSpec_chars (st : FState) :
    headSpec st = String.ofList ('{' :: encStr "bundle".toList ++ ':' ::
      (Wire.toJ (Fast.answerIx (srcWith st (Forge.Thin.storeOfT st)) (Fast.ownerIx (srcWith st (Forge.Thin.storeOfT st))) .bundle)).enc ++
      ',' :: encStr "history".toList ++ ':' :: (J.arr (((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD []).map
        fun (f, p) => J.obj [("inode", .num f), ("path", strsJ p),
          ("changes", .arr ((historyOf (Forge.Thin.storeOfT st) (mainOf st) f).map .num))])).enc ++
      ',' :: encStr "diffs".toList ++ ':' :: (J.arr []).enc ++ [',']) := by
  rw [bundle_eq]
  unfold headSpec
  simp only [encF_empty, String.append_assoc]
  have hb : (((Repo.files (srcWith st (Forge.Thin.storeOfT st))).getD []).map (blameS (srcWith st (Forge.Thin.storeOfT st)))) =
      ((Mochi.Forge.Api.blamesOut (srcWith st (Forge.Thin.storeOfT st))).map Wire.blameJ).map fun j => String.ofList j.enc := by
    unfold Mochi.Forge.Api.blamesOut blameS
    simp only [List.map_map]
    apply List.map_congr_left
    intro ⟨f, p⟩ _
    simp [encF_empty]
  rw [hb, show (",\"blames\":[" : String) = ",\"blames\":" ++ "[" from by decide, String.append_assoc, arr_enc']
  rw [show ("{\"bundle\":{\"changes\":" : String) = String.ofList ('{' :: encStr "bundle".toList ++ ':' :: '{' :: encStr "changes".toList ++ [':']) from by decide,
    show (",\"files\":" : String) = String.ofList (',' :: encStr "files".toList ++ [':']) from by decide,
    show (",\"conflicts\":" : String) = String.ofList (',' :: encStr "conflicts".toList ++ [':']) from by decide,
    show (",\"blames\":" : String) = String.ofList (',' :: encStr "blames".toList ++ [':']) from by decide,
    show (",\"dirs\":" : String) = String.ofList (',' :: encStr "dirs".toList ++ [':']) from by decide,
    show ("},\"history\":" : String) = String.ofList ('}' :: ',' :: encStr "history".toList ++ [':']) from by decide,
    show (",\"diffs\":[]," : String) = String.ofList (',' :: encStr "diffs".toList ++ ':' :: (J.arr []).enc ++ [',']) from by decide]
  simp only [← String.ofList_append]
  congr 1
  simp [J.enc, encObjTail, List.append_assoc]

theorem line_split (B Hh : J) (k : String) (v : J) (rest : List (String × J)) :
    lineS (.obj (("bundle", B) :: ("history", Hh) :: ("diffs", .arr []) :: (k, v) :: rest)) =
      String.ofList ('{' :: encStr "bundle".toList ++ ':' :: B.enc ++ ',' :: encStr "history".toList ++ ':' ::
        Hh.enc ++ ',' :: encStr "diffs".toList ++ ':' :: (J.arr []).enc ++ [',']) ++
      String.ofList (encStr k.toList ++ ':' :: v.enc ++ encObjTail rest ++ ['}', '\n']) := by
  rw [lineS_eq, ← String.ofList_append]
  congr 1
  simp [J.enc, encObjTail, List.append_assoc]

/-- **The site's head line begins with `headSpec`.** -/
theorem headSpec_prefix (h : DiffL → DiffL) (st : FState) (fl : Option (List (ChangeId × List Flag))) :
    ∃ rest, lineS (setDiffs [] (siteJTH h st fl)) = headSpec st ++ rest := by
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
  exact ⟨_, rfl⟩

/-- **`head-disk` prints the start of `site --lines`' head line**: the bundle, the history and
the emptied diffs, from the store's reads (`HeadOK`, `InOK`), whatever the diffs' rows and flags. -/
theorem headStrD_prefix {st : FState} {H : HeadV} {V : DiskV} {X : HeadIn} (K : HeadOK st H V X.mt)
    (J : InOK st H X) (cap capT : Nat) (h : DiffL → DiffL) (fl : Option (List (ChangeId × List Flag))) :
    ∃ rest, lineS (setDiffs [] (siteJTH h st fl)) = headStrD H V X cap capT ++ rest := by
  rw [headStrD_eq K J]
  exact headSpec_prefix h st fl

end Mochi.Forge.HeadRun
