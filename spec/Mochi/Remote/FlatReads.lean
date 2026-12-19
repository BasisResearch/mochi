import Mochi.Remote.Flat

/-!
# Tree, raw, blame and one change from the flattened lines (C27-R)

On the Cove import a directory, a file's bytes, a blame and one change each took 0.1 to 1 s:
each flattened the head tree again (`Repo.files`, about 0.6 s), and one change expanded every
stored change to find it and built the owner index (+450 MB). With the daemon's `Flat`
(the live files and each one's lines):

* a directory's entries read the live files and lines kept (`entriesFl_eq`);
* a path is resolved in the live files kept (`resolveFl_eq`), and a file's bytes read its lines
  kept (`rawFl_eq`);
* blame resolves its path the same way, then is `BlameF.blameF` as before;
* one change is found among the compact objects and only it is expanded (`changeFl_eq`), its
  edits' paths read from the live files kept.

`readFl2_eq`: for any request, `readFl2 now rt req S fl` is `renderB rt (planOn now req S).reply`
whenever `fl` is `Flat.of` the snapshot's state.
-/

namespace Mochi.Remote.Flat

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Rix
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.Wire Mochi.Forge.LogF Mochi.Forge.BlameF

theorem fs_of (st : FState) : (Flat.of st).fs = Repo.files (srcH st) := rfl

theorem files_srcOfT (st : FState) : Repo.files (Thin.srcOfT st) = Repo.files (srcH st) := rfl

/-! ## A directory -/

def entryOfFl (fl : Flat) (fs : List (Nat × List String)) (p : List String) (x : String × Bool) : Views.Entry :=
  if x.2 then ⟨x.1, true, none, true⟩
  else match fs.find? fun y => y.2 == p ++ [x.1] with
    | some y => ⟨x.1, false, some y.1, (fl.docs.getD y.1 none).isSome⟩
    | none => ⟨x.1, false, none, true⟩

def entriesFl (fl : Flat) (p : List String) : Option (List Views.Entry) :=
  fl.fs.map fun fs => (Views.childNames fs p).map (entryOfFl fl fs p)

theorem entriesFl_eq (st : FState) (p : List String) :
    entriesFl (Flat.of st) p = Views.entries (srcH st) p := by
  unfold entriesFl Views.entries
  rw [fs_of]
  cases h : Repo.files (srcH st) with
  | none => rfl
  | some fs =>
    simp only [Option.map_some, Option.some.injEq]
    apply List.map_congr_left
    intro x _
    unfold entryOfFl Views.entryOf
    by_cases hx : x.2 = true
    · simp only [hx, ite_true]
    · simp only [hx, Bool.false_eq_true, ite_false]
      cases hy : fs.find? (fun y => y.2 == p ++ [x.1]) with
      | none => rfl
      | some y =>
        simp only
        rw [docs_live st h (List.mem_map_of_mem (List.mem_of_find?_eq_some hy))]

/-! ## A path, a file's bytes -/

def resolveFl (fl : Flat) (q : String) : Option Nat :=
  (fl.fs.bind fun fs => fs.find? (pathStr ·.2 == q)).map (·.1)

theorem resolveFl_eq (st : FState) (q : String) : resolveFl (Flat.of st) q = resolve (srcH st) q := by
  unfold resolveFl resolve; rw [fs_of]

theorem resolve_live (st : FState) {q : String} {f : Nat} (h : resolve (srcH st) q = some f) :
    ∃ fs, Repo.files (srcH st) = some fs ∧ f ∈ fs.map (·.1) := by
  unfold resolve at h
  cases hfs : Repo.files (srcH st) with
  | none => simp [hfs] at h
  | some fs =>
    simp only [hfs, Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨fs, rfl, List.mem_map_of_mem (List.mem_of_find?_eq_some hy)⟩

def rawFl (st : FState) (fl : Flat) (f : Nat) : Option Bytes := do
  let d ← fl.docs.getD f none
  let ls ← d.mapM (srcH st).text
  pure (joinLines ls)

theorem rawFl_eq (st : FState) {q : String} {f : Nat} (h : resolve (srcH st) q = some f) :
    rawFl st (Flat.of st) f = Views.rawOf (srcH st) f := by
  obtain ⟨fs, hfs, hf⟩ := resolve_live st h
  unfold rawFl Views.rawOf
  rw [docs_live st hfs hf]

/-! ## One change -/

theorem expandT_id (o : CObj) : (Thin.expandT o).id = o.id := rfl

theorem find?_map_expandT (i : ChangeId) : ∀ os : List CObj,
    (os.map Thin.expandT).find? (fun c => c.id == i) = (os.find? fun o => o.id == i).map Thin.expandT
  | [] => rfl
  | o :: os => by
    simp only [List.map_cons, List.find?_cons, expandT_id]
    split <;> simp [find?_map_expandT i os]

/-- `Views.changeAt` of the store: found among the compact objects, then expanded alone. -/
def changeAtF (st : FState) (i : ChangeId) : Option (Change R) :=
  ((objsOf st).find? fun o => o.id == i).map Thin.expandT

theorem changeAtF_eq (st : FState) (i : ChangeId) : changeAtF st i = Views.changeAt (Thin.srcOfT st) i := by
  unfold changeAtF Views.changeAt
  rw [show (Thin.srcOfT st).store = (objsOf st).map Thin.expandT from storeOfT_objs st, find?_map_expandT]

def editsOfFl (fl : Flat) (c : Change R) : List Views.Edit :=
  c.writes.eraseDups.map fun p =>
    ⟨p, ((fl.fs.getD []).find? fun x => fileKey x.1 == p).map (·.2), decide (p = treePath),
      Views.insIds c p, Views.delIds c p⟩

/-- The answer to `change i`. -/
def changeFl (st : FState) (fl : Flat) (i : ChangeId) : Answer :=
  match changeAtF st i with
  | none => .change i none []
  | some c => .change i (some (Repo.ChangeInfo.of st.main.toList c))
      ((editsOfFl fl c).map (fun e => withOps (srcH st) c (editOut (srcH st) e)))

theorem changeFl_eq (st : FState) (i : ChangeId) :
    changeFl st (Flat.of st) i = answer (Thin.srcOfT st) (.change i) := by
  simp only [changeFl, answer, changeAtF_eq]
  cases Views.changeAt (Thin.srcOfT st) i with
  | none => rfl
  | some c =>
    simp only [editsOut, Views.editsOf, editsOfFl, fs_of, files_srcOfT]
    rfl

/-! ## The reply -/

/-- The requests `readFl2` answers from the flattened lines. -/
def usesFl2 : Req → Bool
  | .forge (.tree _) | .forge (.raw _) | .forge (.blame _) | .forge (.change _) => true
  | req => usesFl req

def readFl2 (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat) : ByteArray :=
  match req, S.st with
  | .forge (.tree d), .ok _ => sayB rt (encode (.tree d (entriesFl fl (Views.pathParts d))) ++ "\n").toUTF8
  | .forge (.raw q), .ok st => sayB rt (encode (match resolveFl fl q with
      | none => .noFile q
      | some f => .raw q ((rawFl st fl f).map bytesOut)) ++ "\n").toUTF8
  | .forge (.blame q), .ok st => sayB rt (encode (match resolveFl fl q with
      | none => .noFile q
      | some f => .blame q f ((blameF st f).map (·.map (hunkOut (srcH st).text)))) ++ "\n").toUTF8
  | .forge (.change i), .ok st => sayB rt (encode (changeFl st fl i) ++ "\n").toUTF8
  | _, _ => readFl now rt req S fl

theorem serveR_say (q : Query) (st : FState) (h : storeFree q = true) :
    serveR q st = [say (encode (answer (srcH st) q) ++ "\n")] := by
  cases q <;> simp_all [storeFree, serveR]

/-- **`readFl2` is the reply `planOn` gives, rendered by `renderB`**, for the flattened lines of
the snapshot's state. -/
theorem readFl2_eq (now : Nat) (rt : Http.Route) (req : Req) (S : Snap) (fl : Flat)
    (h : ∀ st, S.st = .ok st → fl = Flat.of st) :
    readFl2 now rt req S fl = renderB rt (planOn now req S).reply := by
  unfold readFl2
  split
  · rename_i d st hst
    rw [h st hst, sayB_eq, entriesFl_eq]
    simp only [planOn, forgeOn, hst, serveB, serveR_say (.tree d) st rfl, say, answer]
  · rename_i q st hst
    rw [h st hst, sayB_eq, resolveFl_eq]
    simp only [planOn, forgeOn, hst, serveB, serveR_say (.raw q) st rfl, say, answer]
    congr 4
    cases hq : resolve (srcH st) q with
    | none => rfl
    | some f => simp only [rawFl_eq st hq]
  · rename_i q st hst
    rw [h st hst, sayB_eq, resolveFl_eq]
    simp only [planOn, forgeOn, hst, serveB, say]
    rfl
  · rename_i i st hst
    rw [h st hst, sayB_eq, changeFl_eq]
    simp only [planOn, forgeOn, hst, serveB, serveR, storeFree, Bool.false_eq_true, ite_false,
      Fast.serveSt_eq, ← Thin.answer_srcOfT, say]
  · exact readFl_eq now rt _ S fl h

end Mochi.Remote.Flat
