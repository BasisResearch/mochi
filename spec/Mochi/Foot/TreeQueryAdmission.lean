import Mochi.Foot.TreeReadMapLand

namespace Mochi.Foot.TreeQueryAdmission
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Forge.HeadTree

def records (o : CObj) : List Bytes :=
  [Record.submit (objHash (cobjC.enc o)),Record.land o.id].map (Record.codec Codec.bytes).enc

def baseOK (R : Rd) (base : Option Base) : Bool :=
  match base.bind (baseTreeRd R) with
  | none => false
  | some tree => (TreeK.flatten tree).isSome

def preparedBatch (D : StoreRd) (N A : Rd) (xs ys : List Bytes) (checked : Bool)
    (base : Option Base) (p : Plan) : Bool :=
  match p.batch with
  | some b =>
    if b.objs == xs && b.recs == ys then
      if !checked then true else
      baseOK N base && (TreeK.flatten ⟨(A.head []).treeOps.toList⟩).isSome
    else admitRd D checked base p
  | none => admitRd D checked base p

def prepared (D : StoreRd) (N A : Rd) (o : CObj) (checked : Bool)
    (base : Option Base) (p : Plan) : Bool :=
  preparedBatch D N A [cobjC.enc o] (records o) checked base p

theorem baseOK_map (g : Tree.Op → Tree.Op) (R : Rd) (V : TreeReadMap.Valid g R)
    (base : Option Base) : baseOK (TreeReadMap.reader g R) base = baseOK R base := by
  cases base with
  | none => rfl
  | some b =>
    cases b with
    | head fr =>
      have hf : frontierRd (TreeReadMap.reader g R) = frontierRd R := rfl
      simp only [baseOK,Option.bind_some,baseTreeRd,hf]
      by_cases h : fr = frontierRd R
      · simp only [h,ite_true,TreeReadMap.reader,TreeReadMap.get,treePath,
          TreePastCut.frc_treeOps,Array.toList_map]
        exact congrArg Option.isSome (flatten_map (show Keeps (R.head []).treeOps.toList g from V.1))
      · simp only [h,ite_false]
    | change i =>
      have hm : (TreeReadMap.reader g R).main = R.main := rfl
      simp only [baseOK,Option.bind_some,baseTreeRd,hm]
      by_cases h : R.main.contains i = true
      · simp only [h,ite_true,TreeReadMap.reader,TreeReadMap.get,treePath,
          TreePastCut.frc_treeOps,Array.toList_map]
        exact congrArg Option.isSome (flatten_map (show Keeps (R.snap i []).treeOps.toList g from V.2 i))
      · simp only [h,Bool.false_eq_true,ite_false]

theorem preparedBatch_eq {D : StoreRd} {st u : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (g : Tree.Op → Tree.Op) (V : TreeReadMap.Valid g D.reads) (xs ys : List Bytes)
    {A : Rd} (he : st.extend xs ys = .ok u)
    (hA : A.Agrees u)
    (Vp : TreeReadMap.Valid g A)
    (checked : Bool) (base : Option Base) (p : Plan) :
    preparedBatch D (TreeReadMap.reader g D.reads) (TreeReadMap.reader g A)
      xs ys checked base p = admitRd D checked base p := by
  unfold preparedBatch
  cases hp : p.batch with
  | none => rfl
  | some b =>
    simp only [hp]
    split
    · next hb =>
      obtain ⟨hx,hy⟩ : (b.objs == xs) = true ∧ (b.recs == ys) = true := by
        simpa only [Bool.and_eq_true] using hb
      have hx := (beq_iff_eq).mp hx
      have hy := (beq_iff_eq).mp hy
      have hs := StoreRd.after_sound hl I hD b.objs b.recs
      have he' : st.extend b.objs b.recs = .ok u := by rw [hx,hy]; exact he
      rw [he'] at hs
      cases hn : D.after b.objs b.recs with
      | error e => rw [hn] at hs; exact hs.elim
      | ok next =>
        rw [hn] at hs
        have hf : (TreeK.flatten ⟨((TreeReadMap.reader g A).head []).treeOps.toList⟩).isSome =
            (TreeK.flatten ⟨(next.reads.head []).treeOps.toList⟩).isSome := by
          simp only [TreeReadMap.reader,TreeReadMap.get,TreePastCut.frc_treeOps,Array.toList_map,
            flatten_map (show Keeps (A.head []).treeOps.toList g from Vp.1)]
          simp only [hA.head,hs.reads.head]
        rw [baseOK_map g D.reads V,hf]
        cases checked with
        | false => rfl
        | true =>
          simp only [admitRd,hp,hn,Bool.not_true,Bool.false_eq_true,ite_false,baseOK]
          cases base.bind (baseTreeRd D.reads) with
          | none => rfl
          | some tree =>
            cases h : (TreeK.flatten tree).isSome <;> simp [h,treePath]
    · rfl

theorem prepared_eq {D : StoreRd} {st u : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hD : D.Agrees st)
    (g : Tree.Op → Tree.Op) (V : TreeReadMap.Valid g D.reads) (o : CObj)
    (he : st.extend [cobjC.enc o] (records o) = .ok u)
    (hA : (PreviewRd.result D.reads o).Agrees u)
    (Vp : TreeReadMap.Valid g (PreviewRd.result D.reads o))
    (checked : Bool) (base : Option Base) (p : Plan) :
    prepared D (TreeReadMap.reader g D.reads) (TreeReadMap.reader g (PreviewRd.result D.reads o))
      o checked base p = admitRd D checked base p := by
  exact preparedBatch_eq hl I hD g V _ _ he hA Vp checked base p

#print axioms prepared_eq
end Mochi.Foot.TreeQueryAdmission
