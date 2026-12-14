import Mochi.Disk.BootCache
import Mochi.Disk.TextMap
import Mochi.Disk.CellsA

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec
set_option maxHeartbeats 1000000

theorem textSpans_go_bound (arr : ByteArray) (n j : Nat)
    (acc rows : List (Nat × Nat × Nat))
    (ha : ∀ r ∈ acc, r.2.1+r.2.2 ≤ arr.size)
    (h : R2.textSpans.go arr n j acc = some rows) :
    ∀ r ∈ rows, r.2.1+r.2.2 ≤ arr.size := by
  induction n generalizing j acc rows with
  | zero =>
    simp only [R2.textSpans.go,Option.some.injEq] at h
    subst rows
    intro r hr
    exact ha r (List.mem_reverse.1 hr)
  | succ n ih =>
    rw [R2.textSpans.go] at h
    cases h1 : BCodec.decNatB arr j with
    | none => simp [h1] at h
    | some xj =>
      obtain ⟨x,j1⟩ := xj
      simp only [h1,Option.bind_some] at h
      cases h2 : BCodec.decNatB arr j1 with
      | none => simp [h2] at h
      | some lj =>
        obtain ⟨len,j2⟩ := lj
        simp only [bind,Option.bind,h2] at h
        split at h
        · next hb =>
          apply ih (j2+len) ((x,j2,len)::acc) rows ?_ h
          intro r hr
          rcases List.mem_cons.1 hr with rfl | hr
          · exact hb
          · exact ha r hr
        · cases h

theorem textSpans_bound (arr : ByteArray) {rows : List (Nat × Nat × Nat)}
    (h : R2.textSpans arr = some rows) : ∀ r ∈ rows, r.2.1+r.2.2 ≤ arr.size := by
  unfold R2.textSpans at h
  cases hh : R2.objHead.dec arr 0 with
  | none => simp [hh] at h
  | some hj =>
    obtain ⟨_,j⟩ := hj
    simp only [hh,Option.bind_some] at h
    cases hn : BCodec.decNatB arr j with
    | none => simp [hn] at h
    | some nj =>
      obtain ⟨n,j'⟩ := nj
      simp only [bind,Option.bind,hn] at h
      exact textSpans_go_bound arr n j' [] rows (by simp) h

theorem slice_prefix {old fresh : Mmap} {y : ByteArray}
    (hm : fresh.model = old.model ++ y) (p n : Nat) (hb : p+n ≤ old.model.size) :
    fresh.slice p n = old.slice p n := by
  unfold Mmap.slice
  rw [hm,extract_append_bound old.model y p (p+n) hb]

/-- Existing checked spans are unchanged when their payload and index entry
remain in the covered prefix. Parser bounds cover empty texts as well. -/
theorem checkedTextSpans_prefix (old fresh : RdTables) (y : ByteArray) (c p n : Nat)
    (hm : fresh.objects.model = old.objects.model ++ y)
    (hl : lookupM old.index c = some (p,n))
    (hf : lookupM fresh.index c = some (p,n))
    (hb : p+n ≤ old.objects.model.size) :
    checkedTextSpans fresh c = checkedTextSpans old c := by
  have hp := slice_prefix hm p n hb
  unfold checkedTextSpans changeAtMS
  rw [hl,hf]
  simp only [Option.bind_some]
  simp only [hp]
  cases ho : decodeB cobjB (old.objects.slice p n) with
  | none => simp only [ho,Option.bind_none]
  | some o =>
    simp only [ho]
    simp only [hp]
    cases hs : R2.textSpans (old.objects.slice p n) with
    | none => simp only [hs]
    | some spans =>
      simp only [hs]
      have hsize : (old.objects.slice p n).size ≤ n := by
        rw [← BA.length_toList,Mmap.slice,BA.toList_extract,List.length_take,List.length_drop]
        omega
      have hv : spans.map (fun (x,off,len) => (x,fresh.objects.slice (p+off) len)) =
          spans.map (fun (x,off,len) => (x,old.objects.slice (p+off) len)) := by
        apply List.map_congr_left
        intro row hrow
        obtain ⟨x,off,len⟩ := row
        have hr := textSpans_bound _ hs (x,off,len) hrow
        dsimp only at hr
        have ht := slice_prefix hm (p+off) len (by omega)
        exact congrArg (fun b => (x,b)) ht
      rw [hv]

theorem textSpanRows_reuse (old fresh : RdTables) (y : ByteArray) (tail : List Nat)
    (hm : fresh.objects.model = old.objects.model ++ y)
    (horder : fresh.small.storeOrder.toList = old.small.storeOrder.toList ++ tail)
    (hi : ∀ c ∈ old.small.storeOrder.toList, ∃ p n,
      lookupM old.index c = some (p,n) ∧ lookupM fresh.index c = some (p,n) ∧
      p+n ≤ old.objects.model.size) :
    textSpanRows fresh = textSpanRows old ++ tail.flatMap (checkedTextSpans fresh) := by
  have he : old.small.storeOrder.toList.flatMap (checkedTextSpans fresh) = textSpanRows old := by
    unfold textSpanRows
    unfold List.flatMap
    apply congrArg List.flatten
    apply List.map_congr_left
    intro c hc
    obtain ⟨p,n,hl,hf,hb⟩ := hi c hc
    exact checkedTextSpans_prefix old fresh y c p n hm hl hf hb
  unfold textSpanRows at he ⊢
  rw [horder,List.flatMap_append,he]

/-- Rewrite the header and append numeric text rows, retaining old payload
bytes directly rather than decoding millions of old rows. -/
def appendTextRows (raw : ByteArray) (count : Nat) (scan : Bool × Option Nat)
    (rows : List (Nat × Nat × Nat)) : ByteArray :=
  let cs := ixCells rows
  let s := rows.foldl textOrderStep scan
  hdrB (if s.1 then tabMagicS else tabMagic) (count+cs.length) ++
    raw.extract 16 raw.size ++ cellsBA cs.toArray

theorem encIx_body (rows : List (Nat × Nat × Nat)) :
    ((encIx rows).extract 16 (encIx rows).size).toList = bodyT (ixCells rows) := by
  rw [BA.toList_extract]
  have ht : ((encIx rows).toList.drop 16).length = (encIx rows).size-16 := by simp
  rw [← ht,List.take_length]
  unfold encIx encTM
  rw [BA.toList_toByteArray]
  have hh : (u64s (if strictIdsB rows then tabMagicS else tabMagic) ++ u64s (ixCells rows).length).length = 16 := by
    simp only [List.length_append,u64s_length]
  rw [← hh,List.drop_left]

theorem appendTextRows_eq (old rows : List (Nat × Nat × Nat)) :
    appendTextRows (encIx old) (ixCells old).length (old.foldl textOrderStep (true,none)) rows =
      encIx (old ++ rows) := by
  have hs : (rows.foldl textOrderStep (old.foldl textOrderStep (true,none))).1 = strictIdsB (old++rows) := by
    rw [← List.foldl_append,textOrderScan_eq]
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
  unfold appendTextRows
  dsimp only
  rw [hs]
  rw [BA.toList_append,BA.toList_append,encIx_body]
  simp only [cellsBA_eq,cellsB,BA.toList_toByteArray,
    List.toList_toArray,hdrB,encIx,encTM,ixCells_append,List.length_append,
    bodyT,List.flatMap_append,List.append_assoc]

/-- The cache extension writes the exact full text index, under the same
canonical-prefix certificate used by the mapped reader. -/
theorem textIndexMemo_eq (old fresh : RdTables) (y : ByteArray) (tail : List Nat)
    (hm : fresh.objects.model = old.objects.model ++ y)
    (horder : fresh.small.storeOrder.toList = old.small.storeOrder.toList ++ tail)
    (hi : ∀ c ∈ old.small.storeOrder.toList, ∃ p n,
      lookupM old.index c = some (p,n) ∧ lookupM fresh.index c = some (p,n) ∧
      p+n ≤ old.objects.model.size) :
    appendTextRows (encIx (textSpanRows old)) (ixCells (textSpanRows old)).length
      ((textSpanRows old).foldl textOrderStep (true,none))
      (tail.flatMap (checkedTextSpans fresh)) = encIx (textSpanRows fresh) := by
  rw [appendTextRows_eq,textSpanRows_reuse old fresh y tail hm horder hi]

/-- Boot compares the proposed bytes against the original streaming builder.
The selection needs no healthy/canonical-prefix premise. The I/O shell still
has its original obligation to write the canonical stream faithfully. -/
theorem checkedTextIndex_eq (D : RdTables) (candidate : Option ByteArray) :
    (checkedMemo (encIx (textSpanRows D)) candidate).1 = encIx (textSpanRows D) :=
  checkedMemo_eq _ _

#print axioms checkedTextIndex_eq

#print axioms textSpans_bound
#print axioms checkedTextSpans_prefix
#print axioms textSpanRows_reuse
#print axioms appendTextRows_eq
#print axioms textIndexMemo_eq
end Mochi.Disk
