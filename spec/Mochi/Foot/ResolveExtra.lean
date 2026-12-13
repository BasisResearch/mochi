import Mochi.Foot.RefreshResult
import Mochi.Foot.PreviewRead

namespace Mochi.Foot.ResolveRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge Mochi.Forge.Json

def nextRows (R : Rd) (o : CObj) (r : Report) (rows : List (ChangeId × List Flag)) :
    List (ChangeId × List Flag) := rows ++ rowOf o.id r.flags

theorem extendRows_one {s : FState} (M : List ChangeId) (i : ChangeId)
    (hm : mainOf s = M ++ [i]) (c : Change Mochi.Impl.R) (r : Report)
    (hr : hotRep s i = .ok (s,c,r)) (rows : List (ChangeId × List Flag)) :
    extendRows s M.length rows = rows ++ rowOf i r.flags := by
  unfold extendRows
  rw [hm]
  simp only [List.drop_append_length, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.length_append, List.length_singleton, Nat.add_comm]
  simp only [ite_true]
  unfold lastRow
  rw [hm]
  simp only [List.getElem?_append, Nat.lt_irrefl, ite_false, Nat.sub_self, List.getElem?_cons_zero, hr]

def extra (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String)
    (ids : List String) (c : Change Mochi.Impl.R) (_r : Report) :
    List Action × List (String × Json.J) × Nat :=
  resolveExtraOf now ws ids (readItems R rows) c

theorem extra_eq {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv)
    (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String) (ids : List String)
    (c : Change Mochi.Impl.R) (r : Report) :
    extra R rows now ws ids c r = resolveExtraOf now ws ids (itemsC rows s) c := by
  rw [extra, readItems_eq hR I]



def staleViaRead (R : Rd) (inp : Input) (files : WorkspaceB) (r : Report) :
    List (List String × List (List String)) :=
  if inp.imports.isEmpty || Flag.stale ∉ r.flags then [] else
  match Base.parse inp.base with
  | none => []
  | some b =>
    let v := ReplyRd.view R (baseOnRd R b).1
    let roots := builtRootsB (ReplyRd.fileAt v) files
    let direct := parseReads inp.reads
    let g := parseGraph inp.imports
    let qs := (r.staleBy.flatMap (·.2)).eraseDups.filterMap (keyPath (ReplyRd.src R []))
    (qs.filter fun q => !roots.contains q && !direct.contains q).filterMap
      fun q => (importChain g roots q).map (q, ·)

/-- Reuse each view's lazy path/content index across the loop. -/
def staleViaReadM (R : Rd) (inp : Input) (files : WorkspaceB) (r : Report) :
    List (List String × List (List String)) :=
  if inp.imports.isEmpty || Flag.stale ∉ r.flags then [] else
  match Base.parse inp.base with
  | none => []
  | some b =>
    let v := ReplyRd.view R (baseOnRd R b).1
    let vc := ReplyRd.lazyCache (Thunk.mk fun _ => v)
    let roots := builtRootsB vc.lookup files
    let direct := parseReads inp.reads
    let g := parseGraph inp.imports
    let qs := (r.staleBy.flatMap (·.2)).eraseDups.filterMap (keyPath (ReplyRd.src R []))
    (qs.filter fun q => !roots.contains q && !direct.contains q).filterMap
      fun q => (importChain g roots q).map (q, ·)

@[csimp] theorem staleViaRead_eq_M : @staleViaRead = @staleViaReadM := by
  funext R inp files r
  unfold staleViaReadM
  simp only [ReplyRd.lazyCache_lookup, Thunk.get] <;> rfl


theorem staleViaRead_eq {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv)
    (inp : Input) (files : WorkspaceB) (r : Report) :
    staleViaRead R inp files r = staleViaB inp files s r := by
  have hfiles (b : Base) : ReplyRd.fileAt (ReplyRd.view R (baseOnRd R b).1) =
      fileAt (match (baseOn s b).1 with | some n => s.changeView n | none => s.headView) := by
    funext p
    rw [baseOnRd_eq hR, ReplyRd.view_eq hR I, ReplyRd.fileAt_ofView]
    cases (baseOn s b).1 <;> rfl
  unfold staleViaRead staleViaB
  simp only [hfiles, ReplyRd.src_eq hR]
  by_cases hg : (inp.imports.isEmpty || decide (Flag.stale ∉ r.flags)) = true
  · simp only [if_pos hg]
  · simp only [if_neg hg]
    cases hb : Base.parse inp.base with
    | none => rfl
    | some b => cases (baseOn s b).1 <;> rfl

def fieldsRead (R : Rd) (inp : Input) (files : WorkspaceB) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (extra : PreviewRd.ReadExtra) : PreviewRd.ReadExtra :=
  fun c r =>
    let (ev, xj, code) := extra c r
    let fieldStr : Fields.Key → String := fun k => ".".intercalate k
    let valS : Option Fields.Val → String := fun v => v.getD "removed"
    let valJ : Option Fields.Val → J := fun v => match v with | none => .null | some x => .str x
    let fcJ : J := .arr (fc.map fun (p, ks) => .obj
      [("path", .str (pathStr p)),
       ("fields", .arr (ks.map fun (k, a, b) => .obj
         [("field", .str (fieldStr k)), ("main", valJ a), ("mine", valJ b)]))])
    -- the board's values are whole task fields: name the field, not its text
    let conflictLine := fun (p : List String) (k : Fields.Key) (a b : Option Fields.Val) =>
      if isBoard p then
        match k with
        | [i] => s!"field conflict: {pathStr p} task {i} (removed on one side, changed on the other)\n"
        | [i, n] => s!"field conflict: {pathStr p} task {i} field {n} (changed on both sides)\n"
        | _ => s!"field conflict: {pathStr p} {fieldStr k}\n"
      else s!"field conflict: {pathStr p} {fieldStr k} (main {valS a}, yours {valS b})\n"
    let texts : List String := if json then [] else
      (fc.flatMap fun (p, ks) => ks.map fun (k, a, b) => conflictLine p k a b) ++
      (un.map fun p => s!"{pathStr p} did not parse as a typed file; merged as lines\n") ++
      -- C15b-D1: the import edge that made it stale
      (staleViaRead R inp files r).map (fun (_, ch) =>
        s!"stale through imports: {" → ".intercalate (ch.map pathStr)} (the last changed on main since your base)\n") ++
      -- C15d: a line conflict whose fields merge cleanly (the client's follow-up asks for it)
      (if Flag.conflicted ∈ r.flags then
        mg.map fun (p, _) => s!"field merge: {pathStr p} merges cleanly by field\n" else [])
    (ev ++ texts.map say ++
      (if fc.isEmpty then [] else
        [event inp.now "field_conflict" [("workspace", .str c.info.agent),
          ("change", .num c.id), ("paths", fcJ)]]),
     xj ++ [("stale_via", .arr ((staleViaRead R inp files r).map fun (q, ch) => .obj
              [("path", .str (pathStr q)), ("via", .arr (ch.map fun p => .str (pathStr p)))])),
            ("field_conflicts", fcJ),
            ("field_unparsed", .arr (un.map fun p => .str (pathStr p))),
            -- the typed merge of each clean typed path: what a resolver writes
            ("field_merged", .arr (mg.map fun (p, t) => .obj
              [("path", .str (pathStr p)), ("text", .str t)]))],
     max code (if fc.isEmpty then exitOk else exitFlagged))

theorem fieldsRead_eq {R : Rd} {s : FState} (hR : R.Agrees s) (I : s.Inv)
    (inp : Input) (files : WorkspaceB) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (extra : PreviewRd.ReadExtra) (S : List (Change Mochi.Impl.R))
    (c : Change Mochi.Impl.R) (r : Report) :
    fieldsRead R inp files json fc un mg extra c r =
      withFieldsB inp files json fc un mg (PreviewRd.extraOf extra) s S c r := by
  unfold fieldsRead withFieldsB
  dsimp only [PreviewRd.extraOf]
  rw [staleViaRead_eq hR I]
  rfl




def callback (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) : Rd → PreviewRd.ReadExtra :=
  fun A c r =>
    let inner := extra A (rows ++ rowOf R.nextChange r.flags) inp.now ws ids
    let fields := fieldsRead A inp files json fc un mg inner
    withBuildReads json gr (PreviewRd.extraOf fields) default [] c r

theorem fields_congr (inp : Input) (files : WorkspaceB) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (ex ex' : Agent.Extra) (s : FState) (S : List (Change Mochi.Impl.R))
    (c : Change Mochi.Impl.R) (r : Report) (hx : ex s S c r = ex' s S c r) :
    withFieldsB inp files json fc un mg ex s S c r =
      withFieldsB inp files json fc un mg ex' s S c r := by
  unfold withFieldsB
  rw [hx]

set_option maxHeartbeats 1000000 in
theorem callback_eq {R : Rd} {st u : FState} (hR : R.Agrees st)
    (o : CObj) (hid : o.id = R.nextChange) (hA : (PreviewRd.result R o).Agrees u) (Iu : u.Inv)
    (c : Change Mochi.Impl.R) (r : Report) (hr : hotRep u o.id = .ok (u,c,r))
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) :
    callback R rows inp files json ws ids gr fc un mg (PreviewRd.result R o) c r =
      withBuildReads json gr (withFieldsB inp files json fc un mg
        (resolveExtraT rows (mainOf st).length inp.now ws ids)) u (Thin.storeOfT u) c r := by
  have hm : mainOf u = R.main.toList ++ [o.id] := by
    rw [mainOf, ← hA.main]
    change (R.main.push o.id).toList = R.main.toList ++ [o.id]
    rw [Array.toList_push]
  have hrows := extendRows_one R.main.toList o.id hm c r hr rows
  have hlen : R.main.toList.length = (mainOf st).length := by rw [hR.main]; rfl
  rw [hlen, hid] at hrows
  let inner := extra (PreviewRd.result R o) (rows ++ rowOf R.nextChange r.flags) inp.now ws ids
  have hex : PreviewRd.extraOf inner u (Thin.storeOfT u) c r =
      resolveExtraT rows (mainOf st).length inp.now ws ids u (Thin.storeOfT u) c r := by
    dsimp only [PreviewRd.extraOf, inner]
    rw [extra_eq hA Iu]
    unfold resolveExtraT
    rw [hrows]
  have hf := fields_congr inp files json fc un mg (PreviewRd.extraOf inner)
    (resolveExtraT rows (mainOf st).length inp.now ws ids) u (Thin.storeOfT u) c r hex
  change (withBuildReads json gr (PreviewRd.extraOf (fieldsRead (PreviewRd.result R o) inp files json fc un mg inner)))
    default [] c r = _
  unfold withBuildReads
  dsimp only [PreviewRd.extraOf]
  rw [fieldsRead_eq hA Iu, hf]

end Mochi.Foot.ResolveRd
