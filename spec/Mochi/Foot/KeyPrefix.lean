import Mochi.Foot.CompactKeys
import Mochi.Foot.WsDirect
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk

/-- Every positive entry is the compact metadata of the current object.
Absent entries always use the current reader, including appended changes. -/
def KeyCache.Valid (cache : KeyCache) (R : Rd) : Prop :=
  ∀ c m, cache.entries[c]? = some m → ∃ o, R.obj c = some o ∧ changeKeys o = m

theorem makeKeys_valid (get : Nat → Option CObj) (order : List Nat) (R : Rd) (ho : R.obj = get) :
    (makeKeys get order).Valid R := by
  intro c m hc
  have h := KeyEnv.buildMap_inv (fun j => (get j).map changeKeys) order {} (fun _ => .inl (by simp)) c
  change (makeKeys get order).entries[c]? = none ∨
    (makeKeys get order).entries[c]? = (get c).map changeKeys at h
  rcases h with h | h
  · rw [hc] at h; cases h
  · rw [hc] at h
    cases hg : get c with
    | none => simp [hg] at h
    | some o =>
      refine ⟨o,?_,?_⟩
      · rw [ho]; exact hg
      · simpa only [hg,Option.map_some,Option.some.injEq] using h.symm

theorem KeyCache.valid_grow {cache : KeyCache} {R S : Rd} {st next : FState}
    (h : cache.Valid R) (hR : R.Agrees st) (hS : S.Agrees next) (g : Grow st next) : cache.Valid S := by
  intro c m hc
  obtain ⟨o,ho,hm⟩ := h c m hc
  exact ⟨o,(hS.obj c).trans (g.chg c o ((hR.obj c).symm.trans ho)),hm⟩

theorem changes_extend {st next : FState} {xs ys : List Bytes} (he : st.extend xs ys = .ok next) :
    ∀ (c : ChangeId) (o : CObj), st.changes[c]? = some o → next.changes[c]? = some o := by
  unfold FState.extend at he
  cases hos : xs.foldlM (fun s b => (FObjs.put b s).map (·.2)) st.objs with
  | none => simp [hos] at he
  | some os =>
    simp only [hos] at he
    cases hrs : ys.mapM (Record.codec Codec.bytes).decode with
    | none => simp [hrs] at he
    | some rs =>
      simp only [hrs] at he
      exact (grow_replays rs he).chg

theorem KeyCache.valid_extend {cache : KeyCache} {R S : Rd} {st next : FState}
    (h : cache.Valid R) (hR : R.Agrees st) (hS : S.Agrees next) {xs ys : List Bytes}
    (he : st.extend xs ys = .ok next) : cache.Valid S := by
  intro c m hc
  obtain ⟨o,ho,hm⟩ := h c m hc
  exact ⟨o,(hS.obj c).trans (changes_extend he c o ((hR.obj c).symm.trans ho)),hm⟩

def cachedDeps (cache : KeyCache) (R : Rd) (c : Nat) : List Nat :=
  match cache.entries[c]? with
  | some m => m.deps
  | none => readDeps R c

theorem cachedDeps_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) : cachedDeps cache R = readDeps R := by
  funext c
  unfold cachedDeps
  cases hc : cache.entries[c]? with
  | none => rfl
  | some m =>
    obtain ⟨o,ho,hm⟩ := h c m hc
    rw [← hm]
    simp only [changeKeys,readDeps,ho,Option.map_some,Option.getD_some]

def cachedFrontier (cache : KeyCache) (R : Rd) : List ChangeId :=
  let depd : Std.HashSet ChangeId := R.main.foldl (fun s i =>
    (cachedDeps cache R i).foldl (fun s d => s.insert d) s) {}
  R.main.toList.filter (!depd.contains ·)

theorem cachedFrontier_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) :
    cachedFrontier cache R = readFrontier R := by
  simp only [cachedFrontier,readFrontier,cachedDeps_eq cache R h]

def cachedGate (cache : KeyCache) (R : Rd) : Bool :=
  ordGo (cachedDeps cache R) {} R.storeOrder.toList &&
    ((Std.HashSet.ofList R.storeOrder.toList).size == R.storeOrder.toList.length)

theorem cachedGate_eq (cache : KeyCache) (R : Rd) (h : cache.Valid R) :
    cachedGate cache R = readGate R := by
  rw [cachedGate,cachedDeps_eq cache R h]
  rfl

end Mochi.Foot
namespace Mochi.Foot.Direct
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def wsNewRdCached (cache : KeyCache) (now : Nat) (rt : Http.Route) (req : Req) (R : Rd) :
    Option (List Action × ByteArray) :=
  match rt, req with
  | .proto b _, .agent (.wsNew n none json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match cachedFrontier cache R with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (Base.change f).toJ)]],
          wsNewBytesRd b now json n R f)
      | _ => none
    else none
  | .proto b _, .agent (.wsView n json) inp =>
    if validWsName n && inp.files.isEmpty && inp.base.isEmpty then
      match cachedFrontier cache R with
      | [f] => some ([event now "workspace_new" [("workspace", .str n), ("base", (viewMarker [f]).toJ)]],
          wsNewBytesRdMark b now json n R f (viewMarker [f]))
      | _ => none
    else none
  | _, _ => none

theorem wsNewRdCached_eq (cache : KeyCache) (now rt req R) (h : cache.Valid R) :
    wsNewRdCached cache now rt req R = wsNewRd now rt req R := by
  simp only [wsNewRdCached,wsNewRd,cachedFrontier_eq cache R h]
  rfl

#print axioms wsNewRdCached_eq
#print axioms KeyCache.valid_extend
end Mochi.Foot.Direct
