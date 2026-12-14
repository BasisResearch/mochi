import Mochi.Disk.BootTexts
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Fast

abbrev SpanRow := Nat × Nat × Nat

def spanValue (arr : ByteArray) (r : SpanRow) : Nat × ByteArray :=
  (r.1,arr.extract r.2.1 (r.2.1+r.2.2))

def spanNB (arr : ByteArray) : Nat → Nat → Array SpanRow → Option (List SpanRow × Nat)
  | 0,i,acc => some (acc.toList,i)
  | n+1,i,acc => do
    let (x,j) ← BCodec.decNatB arr i
    let (len,k) ← BCodec.decNatB arr j
    if k+len ≤ arr.size then spanNB arr n (k+len) (acc.push (x,k,len)) else none

theorem spanNB_values (arr : ByteArray) (n i : Nat) (acc : Array SpanRow) :
    (spanNB arr n i acc).map (fun (rows,k) => (rows.map (spanValue arr),k)) =
      BCodec.decNB (BCodec.prod BCodec.nat BCodec.barr) arr n i (acc.map (spanValue arr)) := by
  induction n generalizing i acc with
  | zero => simp [spanNB,BCodec.decNB]
  | succ n ih =>
    simp only [spanNB,BCodec.decNB,BCodec.prod,BCodec.nat,BCodec.barr]
    cases hx : BCodec.decNatB arr i with
    | none => simp [hx]
    | some xi =>
      obtain ⟨x,j⟩ := xi
      simp only [hx,bind,Option.bind]
      cases hl : BCodec.decNatB arr j with
      | none => simp [hl]
      | some lk =>
        obtain ⟨len,k⟩ := lk
        simp only [hl]
        by_cases hb : k+len ≤ arr.size
        · simp only [hb,ite_true,Option.bind_some]
          rw [ih]
          simp only [Array.map_push,spanValue]
          rfl
        · simp [hb]

theorem spanNB_rows (arr : ByteArray) (n i : Nat) (acc : Array SpanRow) :
    (spanNB arr n i acc).map (·.1) = R2.textSpans.go arr n i acc.toList.reverse := by
  induction n generalizing i acc with
  | zero => simp [spanNB,R2.textSpans.go]
  | succ n ih =>
    simp only [spanNB,R2.textSpans.go]
    cases hx : BCodec.decNatB arr i with
    | none => simp [hx]
    | some xi =>
      obtain ⟨x,j⟩ := xi
      simp only [hx,bind,Option.bind]
      cases hl : BCodec.decNatB arr j with
      | none => simp [hl]
      | some lk =>
        obtain ⟨len,k⟩ := lk
        simp only [hl]
        by_cases hb : k+len ≤ arr.size
        · simp only [hb,ite_true,Option.bind_some]
          rw [ih]
          simp only [Array.toList_push,List.reverse_append,List.reverse_singleton,List.singleton_append]
        · simp [hb]

def parseTextSpans (arr : ByteArray) : Option (List SpanRow × Nat) := do
  let (_,j) ← R2.objHead.dec arr 0
  let (n,k) ← BCodec.decNatB arr j
  spanNB arr n k #[]

theorem parseTextSpans_rows (arr : ByteArray) :
    (parseTextSpans arr).map (·.1) = R2.textSpans arr := by
  unfold parseTextSpans R2.textSpans
  cases hh : R2.objHead.dec arr 0 with
  | none => rfl
  | some head =>
    obtain ⟨h,j⟩ := head
    simp only [bind,Option.bind]
    cases BCodec.decNatB arr j with
    | none => rfl
    | some nk =>
      obtain ⟨n,k⟩ := nk
      simp only
      exact spanNB_rows arr n k #[]

-- Reassociate the existing product decoder, keeping only its text field.
theorem cobj_texts_head (arr : ByteArray) :
    (cobjB.dec arr 0).map (fun (o,k) => (o.texts,k)) = (do
      let (_,j) ← R2.objHead.dec arr 0
      (BCodec.list (BCodec.prod BCodec.nat BCodec.barr)).dec arr j) := by
  simp only [cobjB,R2.objHead,BCodec.iso,BCodec.prod,Codec.iso,Codec.prod]
  simp only [bind,pure,Option.map_eq_bind,Option.bind_assoc,Option.bind_some,Function.comp_apply,Prod.eta,Option.bind_fun_some]


theorem parseTextSpans_values (arr : ByteArray) :
    (parseTextSpans arr).map (fun (rows,k) => (rows.map (spanValue arr),k)) =
      (cobjB.dec arr 0).map (fun (o,k) => (o.texts,k)) := by
  rw [cobj_texts_head]
  unfold parseTextSpans
  cases hh : R2.objHead.dec arr 0 with
  | none => rfl
  | some head =>
    obtain ⟨h,j⟩ := head
    simp only [bind,Option.bind,BCodec.list]
    cases BCodec.decNatB arr j with
    | none => rfl
    | some nk =>
      obtain ⟨n,k⟩ := nk
      simp only
      simpa only [Array.map_empty] using spanNB_values arr n k #[]

def finishAt {α : Type} (endPos : Nat) (x : Option (α × Nat)) : Option α :=
  match x with
  | some (a,k) => if k == endPos then some a else none
  | none => none

theorem finishAt_map {α β : Type} (n : Nat) (x : Option (α × Nat)) (f : α → β) :
    finishAt n (x.map fun (a,k) => (f a,k)) = (finishAt n x).map f := by
  cases x with
  | none => rfl
  | some ak =>
    obtain ⟨a,k⟩ := ak
    by_cases h : k == n <;> simp [finishAt,h]

def decodeTextSpans (arr : ByteArray) : Option (List SpanRow) :=
  finishAt arr.size (parseTextSpans arr)

theorem decodeTextSpans_values (arr : ByteArray) :
    (decodeTextSpans arr).map (List.map (spanValue arr)) =
      (decodeB cobjB arr).map (·.texts) := by
  rw [decodeTextSpans,← finishAt_map,parseTextSpans_values,finishAt_map]
  rfl

theorem decodeTextSpans_rows (arr : ByteArray) (rows : List SpanRow)
    (h : decodeTextSpans arr = some rows) : R2.textSpans arr = some rows := by
  unfold decodeTextSpans finishAt at h
  cases hp : parseTextSpans arr with
  | none => simp [hp] at h
  | some rk =>
    obtain ⟨rs,k⟩ := rk
    simp only [hp] at h
    split at h
    · cases h
      rw [← parseTextSpans_rows,hp]
      rfl
    · cases h

theorem extract_subslice (ob : ByteArray) (p n off len : Nat) (h : off+len ≤ n) :
    (ob.extract p (p+n)).extract off (off+len) = ob.extract (p+off) (p+off+len) := by
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
  simp only [BA.toList_extract,Nat.add_sub_cancel_left,List.drop_take,List.drop_drop,List.take_take]
  rw [Nat.min_eq_left (by omega)]


/-- Reproduce the checked span table using one header parse and numeric text
spans. The text payloads need never be allocated just to compare their bytes. -/
def checkedTextSpansDirect (D : RdTables) (c : Nat) : List SpanRow :=
  match lookupM D.index c with
  | none => []
  | some (p,n) =>
    match decodeTextSpans (D.objects.slice p n) with
    | none => []
    | some spans =>
      if ((spans.map (·.1)).foldl monoF (true,none)).1 then
        spans.filterMap fun (x,off,len) =>
          if c < textPackBase && len < textPackBase then
            some (x,p+off,c*textPackBase+len) else none
      else []

theorem spanValues_absolute (om : Mmap) (p n : Nat) (rows : List SpanRow)
    (hs : R2.textSpans (om.slice p n) = some rows) :
    rows.map (fun (x,off,len) => (x,om.slice (p+off) len)) =
      rows.map (spanValue (om.slice p n)) := by
  apply List.map_congr_left
  intro row hr
  obtain ⟨x,off,len⟩ := row
  have hb := textSpans_bound (om.slice p n) hs (x,off,len) hr
  have hn : (om.slice p n).size ≤ n := by
    simp only [Mmap.slice,ByteArray.size_extract]
    omega
  have h : off+len ≤ n := Nat.le_trans hb hn
  unfold spanValue Mmap.slice
  dsimp only
  rw [extract_subslice _ p n off len h]

theorem checkedTextSpansDirect_eq (D : RdTables) (c : Nat) :
    checkedTextSpansDirect D c = checkedTextSpans D c := by
  unfold checkedTextSpansDirect checkedTextSpans changeAtMS
  cases hp : lookupM D.index c with
  | none => rfl
  | some pn =>
    obtain ⟨p,n⟩ := pn
    simp only [Option.bind_some]
    have hv := decodeTextSpans_values (D.objects.slice p n)
    cases hd : decodeTextSpans (D.objects.slice p n) with
    | none =>
      rw [hd] at hv
      cases ho : decodeB cobjB (D.objects.slice p n) with
      | none => rfl
      | some o => simp [ho] at hv
    | some spans =>
      rw [hd] at hv
      have hs := decodeTextSpans_rows _ spans hd
      cases ho : decodeB cobjB (D.objects.slice p n) with
      | none => simp [ho] at hv
      | some o =>
        simp only [ho,Option.map_some,Option.some.injEq] at hv
        have hab := spanValues_absolute D.objects p n spans hs
        have hval : spans.map (fun (x,off,len) => (x,D.objects.slice (p+off) len)) = o.texts :=
          hab.trans hv
        simp only [ho,hs,hval,ite_true]
        have hi : o.texts.map (·.1) = spans.map (·.1) := by
          rw [← hv,List.map_map]
          rfl
        rw [hi]

@[csimp] theorem checkedTextSpans_eq_direct : @checkedTextSpans = @checkedTextSpansDirect := by
  funext D c
  exact (checkedTextSpansDirect_eq D c).symm

#print axioms decodeTextSpans_values
#print axioms checkedTextSpansDirect_eq
#print axioms checkedTextSpans_eq_direct
end Mochi.Disk
