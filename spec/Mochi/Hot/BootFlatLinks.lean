import Mochi.Impl.Fast.HeadLinks
import Mochi.Impl.Fast.DocHealth
import Mochi.Hot.GrowthDoc

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Impl.TreeK

/-! A cold positive result seeds persistent links. A cold negative result
keeps the old growth memo, avoiding an additional batch flatten on every miss.
Positive hits do not retain the old graph or scan the live document. -/
def headLinksSeed (st : FState) (ready : FlatGrowth) (docs : Std.HashMap Path HeadLinks) (p : Path) :
    Std.HashMap Path HeadLinks :=
  if 1 < st.main.size then
    match growthDocIds st ready p with
    | none => docs
    | some D => docs.insert p ⟨FL.DocRefs.ofDoc D,headTipsAt st p⟩
  else docs

theorem headLinksSeed_ok (st : FState) (ready : FlatGrowth) (docs : Std.HashMap Path HeadLinks)
    (hd : HeadLinksMapsOK st docs) (k : String) (ks : List String)
    (hread : growthDocIds st ready (k::ks) = FL.flatten st.env (st.head.get (k::ks)).asLines) :
    HeadLinksMapsOK st (headLinksSeed st ready docs (k::ks)) := by
  unfold headLinksSeed
  split
  · cases hc : growthDocIds st ready (k::ks) with
    | none => exact hd
    | some D =>
      have hflat : FL.flatten st.env (st.head.get (k::ks)).asLines = some D := hread.symm.trans hc
      obtain ⟨L,view⟩ := FL.FlatView.of_flatten hflat
      have hn : D.Nodup := by rw [←view.live]; exact view.graph.nd.sublist List.filter_sublist
      have good : (⟨FL.DocRefs.ofDoc D,headTipsAt st (k::ks)⟩ : HeadLinks).OK st (k::ks) :=
        ⟨D,hflat,FL.DocRefs.ofDoc_ok D hn,headTipsAt_ok st (k::ks)⟩
      intro a as d he
      rw [Std.HashMap.getElem?_insert] at he
      split at he
      · next hkey =>
        have hkey : k::ks = a::as := beq_iff_eq.1 hkey
        cases hkey
        cases he
        exact good
      · exact hd a as d he
  · exact hd

def headCleanLinks (st : FState) (healthy : Bool) (memo : FlatGrowth)
    (docs : Std.HashMap Path HeadLinks) (p : Path) : Bool × FlatGrowth × Std.HashMap Path HeadLinks :=
  let fallback := fun _ : Unit =>
    let result := headCleanGrowth st memo p
    (result.1,result.2,docs)
  match p with
  | [] => fallback ()
  | _::_ =>
    if healthy = true ∧ st.main.isEmpty = false then
      match docs[p]? with
      | some _ => (true,memo,docs)
      | none =>
        let result := headCleanGrowth st memo p
        (result.1,(if result.1 then memo else result.2),
          (if result.1 then headLinksSeed st result.2 docs p else docs))
    else fallback ()

theorem headCleanLinks_eq (st : FState) (healthy : Bool) (memo : FlatGrowth)
    (hm : memo.OK st.env) (docs : Std.HashMap Path HeadLinks)
    (hd : healthy = true → HeadLinksMapsOK st docs) (p : Path) :
    (headCleanLinks st healthy memo docs p).1 = headClean st p := by
  cases p with
  | nil => exact headCleanGrowth_bool st memo hm []
  | cons k ks =>
    dsimp only [headCleanLinks]
    split
    · next hit =>
      cases hmemo : docs[k::ks]? with
      | some d =>
        obtain ⟨D,hD,_,_⟩ := hd hit.1 k ks d hmemo
        change true = (FL.flatten st.env (st.head.get (k::ks)).asLines).isSome
        rw [hD]
        rfl
      | none => exact headCleanGrowth_bool st memo hm (k::ks)
    · exact headCleanGrowth_bool st memo hm (k::ks)

theorem headCleanLinks_growth_ok (st : FState) (healthy : Bool) (memo : FlatGrowth)
    (hm : memo.OK st.env) (docs : Std.HashMap Path HeadLinks) (p : Path) :
    (headCleanLinks st healthy memo docs p).2.1.OK st.env := by
  cases p with
  | nil => exact headCleanGrowth_ok st memo hm []
  | cons k ks =>
    by_cases hit : healthy = true ∧ st.main.isEmpty = false
    · cases hc : docs[k::ks]? with
      | some d => simpa only [headCleanLinks,if_pos hit,hc] using hm
      | none =>
        by_cases check : (headCleanGrowth st memo (k::ks)).1 = true
        · simpa only [headCleanLinks,if_pos hit,hc,if_pos check] using hm
        · simpa only [headCleanLinks,if_pos hit,hc,if_neg check] using
            headCleanGrowth_ok st memo hm (k::ks)
    · simpa only [headCleanLinks,if_neg hit] using headCleanGrowth_ok st memo hm (k::ks)

theorem headCleanLinks_docs_ok (st : FState) (healthy : Bool) (memo : FlatGrowth)
    (docs : Std.HashMap Path HeadLinks) (hd : healthy = true → HeadLinksMapsOK st docs)
    (hm : memo.OK st.env) (p : Path) :
    healthy = true → HeadLinksMapsOK st (headCleanLinks st healthy memo docs p).2.2 := by
  intro hh
  cases p with
  | nil => exact hd hh
  | cons k ks =>
    by_cases hit : healthy = true ∧ st.main.isEmpty = false
    · cases hc : docs[k::ks]? with
      | some d => simpa only [headCleanLinks,if_pos hit,hc] using hd hh
      | none =>
        by_cases check : (headCleanGrowth st memo (k::ks)).1 = true
        · simpa only [headCleanLinks,if_pos hit,hc,if_pos check] using
            headLinksSeed_ok st (headCleanGrowth st memo (k::ks)).2 docs (hd hh) k ks
              (growthDocIds_current st memo hm k ks check)
        · simpa only [headCleanLinks,if_pos hit,hc,if_neg check] using hd hh
    · simpa only [headCleanLinks,if_neg hit] using hd hh

def badKeysLinks (st : FState) (healthy : Bool) :
    List Path → FlatGrowth → Std.HashMap Path HeadLinks → List Path × FlatGrowth × Std.HashMap Path HeadLinks
  | [],memo,docs => ([],memo,docs)
  | p::ps,memo,docs =>
    let first := headCleanLinks st healthy memo docs p
    let rest := badKeysLinks st healthy ps first.2.1 first.2.2
    (if first.1 then rest.1 else p::rest.1,rest.2.1,rest.2.2)

theorem badKeysLinks_ok (st : FState) (healthy : Bool) : ∀ ps memo docs,
    memo.OK st.env → (healthy = true → HeadLinksMapsOK st docs) →
    (badKeysLinks st healthy ps memo docs).2.1.OK st.env ∧
      (healthy = true → HeadLinksMapsOK st (badKeysLinks st healthy ps memo docs).2.2) := by
  intro ps
  induction ps with
  | nil => intro memo docs hm hd; exact ⟨hm,hd⟩
  | cons p ps ih =>
    intro memo docs hm hd
    exact ih _ _ (headCleanLinks_growth_ok st healthy memo hm docs p)
      (headCleanLinks_docs_ok st healthy memo docs hd hm p)

theorem badKeysLinks_eq (st : FState) (healthy : Bool) : ∀ ps memo docs,
    memo.OK st.env → (healthy = true → HeadLinksMapsOK st docs) →
    (badKeysLinks st healthy ps memo docs).1 = ps.filter (fun p => !headClean st p) := by
  intro ps
  induction ps with
  | nil => intro memo docs hm hd; rfl
  | cons p ps ih =>
    intro memo docs hm hd
    simp only [badKeysLinks,headCleanLinks_eq st healthy memo hm docs hd p,
      ih _ _ (headCleanLinks_growth_ok st healthy memo hm docs p)
        (headCleanLinks_docs_ok st healthy memo docs hd hm p),List.filter_cons]
    cases headClean st p <;> rfl

#print axioms headCleanLinks_eq
#print axioms badKeysLinks_eq
#print axioms badKeysLinks_ok

structure FlatLinks where
  base : FlatGrowth := {}
  docs : Std.HashMap Path HeadLinks := {}
  healthy : Bool := true

structure FlatLinks.OK (st : FState) (m : FlatLinks) : Prop where
  base : m.base.OK st.env
  cert : m.healthy = true → DocReach st ∧ HeadLinksMapsOK st m.docs

def linksOrders (m : FlatGrowth) (saved : FlatOrders) : FlatGrowth :=
  ⟨⟨⟨saved,m.base.classes.graphs⟩,m.base.ranks⟩,m.growth⟩

theorem linksOrders_ok {E E2 : Env} (m : FlatGrowth) (hm : m.OK E) (saved : FlatOrders)
    (hs : saved.OK E2) : (linksOrders m saved).OK E2 :=
  ⟨⟨⟨hs,hm.base.classes.graphs⟩,hm.base.ranks⟩,hm.growth⟩

def bootLinksState (cache : Std.HashMap Hash ByteArray) (st : FState) (hs : st.SnapsHave)
    (memo : FlatLinks) : Record Hash → Except String (FState × FlatLinks)
  | .submit hash => do
    let some o := cache[hash]?.bind cobjB.decode | throw "missing or undecodable object"
    let log := st.log
    let healthy := memo.healthy && docSubmitOK st o
    let docs := if healthy then memo.docs else {}
    let saved := ordersAfterSubmit st o memo.base.base.classes.orders
    let base := linksOrders memo.base saved
    let some next := st.submit o | throw s!"duplicate change {o.id}"
    pure ({next with log := log ++ [.submit hash]},⟨base,docs,healthy⟩)
  | .land cid => do
    let log := st.log
    let docs := if memo.healthy then headLinksPrepare st cid memo.docs else {}
    let base := memo.base
    let healthy := memo.healthy
    let some next := st.landShared cid hs | throw s!"cannot land change {cid}"
    pure ({next with log := log ++ [.land cid]},⟨base,docs,healthy⟩)

theorem bootLinksState_eq (cache : Std.HashMap Hash ByteArray) (st : FState) (hs : st.SnapsHave)
    (memo : FlatLinks) (r : Record Hash) :
    (bootLinksState cache st hs memo r).map Prod.fst = FState.replayHashStep cache st r := by
  cases r with
  | submit hash =>
    simp only [bootLinksState,FState.replayHashStep]
    cases ho : cache[hash]?.bind cobjB.decode with
    | none => rfl
    | some o => cases ht : st.submit o <;> simp only [ht,Except.map] <;> rfl
  | land cid =>
    simp only [bootLinksState,FState.replayHashStep,FState.landShared_eq]
    cases ht : st.land cid <;> simp only [ht,Except.map] <;> rfl

theorem bootLinksState_ok (cache : Std.HashMap Hash ByteArray) (st : FState) (hs : st.SnapsHave)
    (memo : FlatLinks) (hm : memo.OK st) (r : Record Hash) {next : FState} {out : FlatLinks}
    (h : bootLinksState cache st hs memo r = .ok (next,out)) : out.OK next := by
  cases r with
  | submit hash =>
    simp only [bootLinksState] at h
    cases ho : cache[hash]?.bind cobjB.decode with
    | none => simp [ho] at h
    | some o =>
      simp only [ho] at h
      cases hnext : st.submit o with
      | none => simp [hnext] at h
      | some s =>
        simp only [hnext] at h
        cases h
        refine ⟨linksOrders_ok memo.base hm.base _
          (ordersAfterSubmit_ok hnext _ hm.base.base.classes.orders),?_⟩
        intro hh
        have hg : memo.healthy = true ∧ docSubmitOK st o = true := by
          simpa only [Bool.and_eq_true] using hh
        have hhit : (memo.healthy && docSubmitOK st o) = true := hh
        obtain ⟨reach,docsOK⟩ := hm.cert hg.1
        have reach2 := DocReach.submit reach hg.2 hnext
        refine ⟨DocReach.with_ol reach2 s.objs _,?_⟩
        have F := submit_facts hnext
        have docs : HeadLinksMapsOK s memo.docs := by
          intro k ks d hd
          exact HeadLinks.OK.grow_same_head reach.1 reach2.1 (grow_submit hnext) F.main k ks
            (by rw [F.head]) (docsOK k ks d hd)
        simpa only [hhit,ite_true] using HeadLinksMapsOK.with_ol docs s.objs (st.log ++ [.submit hash])
  | land cid =>
    simp only [bootLinksState] at h
    cases hnext : st.landShared cid hs with
    | none => simp [hnext] at h
    | some s =>
      simp only [hnext] at h
      cases h
      have hl : st.land cid = some s := by rw [← FState.landShared_eq cid st hs]; exact hnext
      refine ⟨?_,?_⟩
      · change memo.base.OK s.env
        rw [KeyEnv.land_env hl]
        exact hm.base
      · intro hh
        have hhit : memo.healthy = true := hh
        obtain ⟨reach,docsOK⟩ := hm.cert hh
        have reach2 := DocReach.land reach hl
        refine ⟨DocReach.with_ol reach2 s.objs _,?_⟩
        have docs := headLinksPrepare_ok reach.1 hl memo.docs docsOK
        simpa only [hhit,ite_true] using HeadLinksMapsOK.with_ol docs s.objs (st.log ++ [.land cid])

theorem bootLinksState_snapsHave (cache : Std.HashMap Hash ByteArray) (st : FState) (hs : st.SnapsHave)
    (memo : FlatLinks) (r : Record Hash) {next : FState} {out : FlatLinks}
    (h : bootLinksState cache st hs memo r = .ok (next,out)) : next.SnapsHave := by
  apply replayHashStep_snapsHave cache hs r
  have he := bootLinksState_eq cache st hs memo r
  rw [h] at he
  exact he.symm

#print axioms bootLinksState_eq
#print axioms bootLinksState_ok
#print axioms bootLinksState_snapsHave

def lastRowLinks (anc : Bool) (st : FState) (X : HotL) (k : Nat) (memo : FlatLinks) : List Flag × FlatLinks :=
  match st.main[k]? with
  | some cid => match st.changes[cid]? with
    | some o =>
      let t := Forge.Thin.expandT o
      let bad := badKeysLinks st memo.healthy (keys t) memo.base memo.docs
      (flagList (!(if anc then staleHTA st X t else staleHT st X t).isEmpty) (!bad.1.isEmpty),
        ⟨bad.2.1,bad.2.2,memo.healthy⟩)
    | none => (stepFlags (storeOf st) (mainOf st) k,memo)
  | none => (stepFlags (storeOf st) (mainOf st) k,memo)

theorem lastRowLinks_eq (anc : Bool) (st : FState) (X : HotL) (k : Nat) (memo : FlatLinks)
    (hm : memo.OK st) : (lastRowLinks anc st X k memo).1 = if anc then lastRowXA st X k else lastRowX st X k := by
  cases hc : st.main[k]? with
  | none => cases anc <;> simp only [lastRowLinks,lastRowXA,lastRowX,hc,Bool.false_eq_true,ite_false,ite_true]
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => cases anc <;> simp only [lastRowLinks,lastRowXA,lastRowX,hc,ho,Bool.false_eq_true,ite_false,ite_true]
    | some o =>
      simp only [lastRowLinks,hc,ho,badKeysLinks_eq st memo.healthy _ _ _ hm.base (fun hh => (hm.cert hh).2)]
      cases anc <;> simp only [lastRowXA,lastRowX,hc,ho,Bool.false_eq_true,ite_false,ite_true]

theorem lastRowLinks_ok (anc : Bool) (st : FState) (X : HotL) (k : Nat) (memo : FlatLinks)
    (hm : memo.OK st) : (lastRowLinks anc st X k memo).2.OK st := by
  cases hc : st.main[k]? with
  | none => simpa only [lastRowLinks,hc] using hm
  | some cid =>
    cases ho : st.changes[cid]? with
    | none => simpa only [lastRowLinks,hc,ho] using hm
    | some o =>
      have good := badKeysLinks_ok st memo.healthy (keys (Forge.Thin.expandT o)) memo.base memo.docs
        hm.base (fun hh => (hm.cert hh).2)
      simp only [lastRowLinks,hc,ho]
      exact ⟨good.1,fun hh => ⟨(hm.cert hh).1,good.2 hh⟩⟩

def bootLinksStep (anc : Bool) (cache : Std.HashMap Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatLinks) (r : Record Hash) : Except String (Boot × FlatLinks) := do
  let acc0 := p.2.1
  let rows0 := p.2.2
  let (st,saved) ← bootLinksState cache p.1 hs memo r
  match r with
  | .submit _ => pure ((st,acc0,rows0),saved)
  | .land cid =>
    let acc := acc0.catchUp st
    let result := lastRowLinks anc st acc.L (st.main.size-1) saved
    pure ((st,acc,rows0 ++ (rowOf cid result.1).toArray),result.2)

theorem bootLinksStep_state (anc : Bool) (cache : Std.HashMap Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatLinks) (r : Record Hash) :
    (bootLinksStep anc cache p hs memo r).map (fun q => q.1.1) = FState.replayHashStep cache p.1 r := by
  rw [←bootLinksState_eq cache p.1 hs memo r]
  cases r <;> simp only [bootLinksStep] <;> cases bootLinksState cache p.1 hs memo _ <;> rfl

theorem bootLinksStep_snapsHave (anc : Bool) (cache : Std.HashMap Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatLinks) (r : Record Hash) {q : Boot} {out : FlatLinks}
    (h : bootLinksStep anc cache p hs memo r = .ok (q,out)) : q.1.SnapsHave := by
  apply replayHashStep_snapsHave cache hs r
  have he := bootLinksStep_state anc cache p hs memo r
  rw [h] at he
  exact he.symm

theorem bootLinksStep_ok (anc : Bool) (cache : Std.HashMap Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatLinks) (hm : memo.OK p.1) (r : Record Hash)
    {q : Boot} {out : FlatLinks} (h : bootLinksStep anc cache p hs memo r = .ok (q,out)) : out.OK q.1 := by
  unfold bootLinksStep at h
  cases hn : bootLinksState cache p.1 hs memo r with
  | error e => simp [hn,bind,Except.bind] at h
  | ok pair =>
    obtain ⟨st,saved⟩ := pair
    have good := bootLinksState_ok cache p.1 hs memo hm r hn
    cases r with
    | submit hash => simp only [hn,bind,Except.bind,pure,Except.pure] at h; cases h; exact good
    | land cid =>
      have good2 := lastRowLinks_ok anc st (p.2.1.catchUp st).L (st.main.size-1) saved good
      simp only [hn,bind,Except.bind,pure,Except.pure] at h
      cases h
      exact good2

theorem lastRowGrowth_value_links (anc : Bool) (st : FState) (X : HotL) (k : Nat) (memo : FlatGrowth)
    (hm : memo.OK st.env) : (lastRowGrowth anc st X k memo).1 = if anc then lastRowXA st X k else lastRowX st X k := by
  calc
    _ = (lastRowRanks anc st X k memo.base).1 := congrArg Prod.fst (lastRowGrowth_eq anc st X k memo hm.caches)
    _ = (lastRowClasses anc st X k memo.base.classes).1 := congrArg Prod.fst
      (lastRowRanks_eq anc st X k memo.base hm.base.caches)
    _ = (lastRowOrders anc st X k memo.base.classes.orders).1 := congrArg Prod.fst
      (lastRowClasses_eq anc st X k memo.base.classes hm.base.classes.graphs)
    _ = _ := lastRowOrders_eq anc st X k memo.base.classes.orders hm.base.classes.orders

theorem bootLinksStep_eq (anc : Bool) (cache : Std.HashMap Hash ByteArray)
    (p : Boot) (hs : p.1.SnapsHave) (memo : FlatLinks) (hm : memo.OK p.1)
    (old : FlatGrowth) (hold : old.OK p.1.env) (r : Record Hash) :
    (bootLinksStep anc cache p hs memo r).map Prod.fst =
      (bootGrowthStep anc cache p hs old r).map Prod.fst := by
  have he := (bootLinksState_eq cache p.1 hs memo r).trans
    (bootOrderState_eq cache p.1 hs old.base.classes.orders r).symm
  dsimp only [bootLinksStep,bootGrowthStep]
  cases hn : bootLinksState cache p.1 hs memo r with
  | error e =>
    rw [hn] at he
    cases hb : bootOrderState cache p.1 hs old.base.classes.orders r with
    | error err => rw [hb] at he; cases he; simp only [hb,bind,Except.bind,Except.map]
    | ok pair => rw [hb] at he; cases he
  | ok pair =>
    obtain ⟨st,saved⟩ := pair
    have good := bootLinksState_ok cache p.1 hs memo hm r hn
    rw [hn] at he
    cases hb : bootOrderState cache p.1 hs old.base.classes.orders r with
    | error err => rw [hb] at he; cases he
    | ok pair =>
      obtain ⟨st2,orders⟩ := pair
      have goodOrders := bootOrderState_ok cache p.1 hs old.base.classes.orders hold.base.classes.orders r hb
      rw [hb] at he
      simp only [Except.map,Except.ok.injEq] at he
      cases he
      have goodOld : (linksOrders old orders).OK st.env := linksOrders_ok old hold orders goodOrders
      cases r with
      | submit hash => simp only [hb,bind,Except.bind,pure,Except.pure,Except.map]
      | land cid =>
        simp only [hb,Except.map,bind,Except.bind,pure,Except.pure]
        rw [lastRowLinks_eq anc st (p.2.1.catchUp st).L (st.main.size-1) saved good]
        change _ = (Except.ok (st,p.2.1.catchUp st,p.2.2 ++
          (rowOf cid (lastRowGrowth anc st (p.2.1.catchUp st).L (st.main.size-1) (linksOrders old orders)).1).toArray) : Except String Boot)
        rw [lastRowGrowth_value_links anc st (p.2.1.catchUp st).L (st.main.size-1) (linksOrders old orders) goodOld]

#print axioms lastRowLinks_eq
#print axioms bootLinksStep_eq
#print axioms bootLinksStep_ok

theorem FlatLinks.OK.with_ol {st : FState} {m : FlatLinks} (h : m.OK st)
    (objs : FObjs) (log : List (Record Hash)) : m.OK {st with objs := objs,log := log} := by
  refine ⟨h.base,?_⟩
  intro hh
  obtain ⟨reach,docs⟩ := h.cert hh
  exact ⟨DocReach.with_ol reach objs log,HeadLinksMapsOK.with_ol docs objs log⟩

def bootLinksGo (anc : Bool) (cache : Std.HashMap Hash ByteArray) :
    (rs : List (Record Hash)) → (p : Boot) → p.1.SnapsHave →
      (memo : FlatLinks) → memo.OK p.1 → List (Record Hash) → Except String Boot
  | [],p,_,_,_,rev => .ok (bootLog p rev.reverse)
  | r::rs,p,hs,memo,hm,rev =>
    match h : bootLinksStep anc cache (bootLog p []) hs memo r with
    | .error e => .error e
    | .ok (q,out) => bootLinksGo anc cache rs q
        (bootLinksStep_snapsHave anc cache (bootLog p []) hs memo r h)
        out (bootLinksStep_ok anc cache (bootLog p []) hs memo (hm.with_ol p.1.objs []) r h) (r::rev)

theorem bootLinksGo_eq (anc : Bool) (cache : Std.HashMap Hash ByteArray)
    (rs : List (Record Hash)) (p : Boot) (hs : p.1.SnapsHave) (memo : FlatLinks) (hm : memo.OK p.1)
    (old : FlatGrowth) (hold : old.OK p.1.env) (rev : List (Record Hash)) :
    bootLinksGo anc cache rs p hs memo hm rev = bootGrowthGo anc cache rs p hs old hold rev := by
  induction rs generalizing p memo old rev with
  | nil => rfl
  | cons r rs ih =>
    have he := bootLinksStep_eq anc cache (bootLog p []) hs memo (hm.with_ol p.1.objs []) old hold r
    simp only [bootLinksGo,bootGrowthGo]
    split
    · next e hn =>
      rw [hn] at he
      simp only [Except.map] at he
      split
      · next err hb => rw [hb] at he; cases he; rfl
      · next q saved hb => rw [hb] at he; cases he
    · next q out hn =>
      rw [hn] at he
      simp only [Except.map] at he
      split
      · next err hb => rw [hb] at he; cases he
      · next q2 saved hb =>
        rw [hb] at he
        cases he
        exact ih q2 _ out _ saved _ (r::rev)

theorem growth_empty_ok_links (E : Env) : ({} : FlatGrowth).OK E :=
  ⟨⟨⟨FlatOrders.empty_ok _,classGraphs_empty_ok⟩,rankMaps_empty_ok⟩,growthMaps_empty_ok⟩

theorem FlatLinks.initial_ok (os : FObjs) :
    ({} : FlatLinks).OK {(default : FState) with objs := os} := by
  refine ⟨growth_empty_ok_links _,?_⟩
  intro _
  refine ⟨DocReach.initial os,?_⟩
  intro k ks d hd
  simp at hd

def bootLinksLinear (anc : Bool) (cache : Std.HashMap Hash ByteArray)
    (rs : List (Record Hash)) (os : FObjs) : Except String Boot :=
  bootLinksGo anc cache rs ({(default : FState) with objs := os},{},#[])
    (FState.snapsHave_default os) {} (FlatLinks.initial_ok os) []

theorem bootLinksLinear_eq (anc : Bool) (cache : Std.HashMap Hash ByteArray)
    (rs : List (Record Hash)) (os : FObjs) :
    bootLinksLinear anc cache rs os =
      bootGrowthLinear anc cache rs ({(default : FState) with objs := os},{},#[])
        (FState.snapsHave_default os) {} (FlatOrders.empty_ok _) := by
  unfold bootLinksLinear bootGrowthLinear
  exact bootLinksGo_eq anc cache rs _ _ _ _ {} (growth_empty_ok_links _) []

def loadRowsLinksB (anc : Bool) (ob lb : ByteArray) : Except String (FState × List (ChangeId × List Flag)) := do
  let (objs,endPos) := readFramesB ob 0
  unless endPos == ob.size do throw "torn tail in .mochi/objects (run `mochi recover`)"
  let some os := buildObjectsHash objs | throw "hash collision in .mochi/objects"
  let (rs,ok) := readRecords Codec.bytes lb.toList
  unless ok do throw "torn tail in .mochi/log (run `mochi recover`)"
  let some rs := rs | throw "undecodable record in .mochi/log"
  let (st,_,rows) ← bootLinksLinear anc (objectHashCache os.objs) rs os
  pure (st,rows.toList)

theorem loadRowsLinksB_eq (anc : Bool) (ob lb : ByteArray) :
    loadRowsLinksB anc ob lb = loadRowsGrowthB anc ob lb := by
  simp only [loadRowsLinksB,loadRowsGrowthB,bootLinksLinear_eq]
  rfl

theorem loadRowsLinksB_shared_eq (ob lb : ByteArray) :
    loadRowsLinksB false ob lb = loadRowsSharedB ob lb :=
  (loadRowsLinksB_eq false ob lb).trans (loadRowsGrowthB_shared_eq ob lb)

theorem loadRowsLinksB_anc_eq (ob lb : ByteArray) :
    loadRowsLinksB true ob lb = loadRowsAncB ob lb :=
  (loadRowsLinksB_eq true ob lb).trans (loadRowsGrowthB_anc_eq ob lb)

#print axioms bootLinksGo_eq
#print axioms bootLinksLinear_eq
#print axioms loadRowsLinksB_eq
#print axioms loadRowsLinksB_shared_eq
#print axioms loadRowsLinksB_anc_eq

def loadRowsLinksSharedB := loadRowsLinksB false
def loadRowsLinksAncB := loadRowsLinksB true

/-! Bind the real replay entry points directly; intermediate alias chains do
not reliably replace already compiled callers. The equations include all bytes,
errors, and unhealthy histories, which retain the existing fallback. -/
@[csimp] theorem loadRowsSharedB_eq_links_direct :
    @loadRowsSharedB = @loadRowsLinksSharedB := by
  funext ob lb
  exact (loadRowsLinksB_shared_eq ob lb).symm

@[csimp] theorem loadRowsTreeB_eq_links_direct :
    @loadRowsTreeB = @loadRowsLinksSharedB := by
  funext ob lb
  exact (loadRowsTreeB_eq ob lb).trans (loadRowsLinksB_shared_eq ob lb).symm

@[csimp] theorem loadRowsAncB_eq_links_direct :
    @loadRowsAncB = @loadRowsLinksAncB := by
  funext ob lb
  exact (loadRowsLinksB_anc_eq ob lb).symm

#print axioms loadRowsSharedB_eq_links_direct
#print axioms loadRowsTreeB_eq_links_direct
#print axioms loadRowsAncB_eq_links_direct
end Mochi.Impl.Agent
