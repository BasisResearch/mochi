import Mochi.Disk.StoreRd
import Mochi.Disk.RTab2
namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

theorem lookupM_eq_rows {xm : Mmap} {ix : List (ChangeId × Nat × Nat)}
    (hx : xm.model = encIx ix) (hf : Fits (ixCells ix))
    (hn : (ixCells ix).length < 256 ^ 8) (i : ChangeId) :
    lookupM xm i = (ix.find? (·.1 == i)).map (·.2) := by
  have hmag : tabMagic < 256 ^ 8 := by unfold tabMagic; decide
  have hmagS : tabMagicS < 256 ^ 8 := by unfold tabMagicS tabMagic; decide
  have hne : tabMagic ≠ tabMagicS := by unfold tabMagicS; omega
  have hcnt : xm.u64 8 / 3 = ix.length := by
    unfold Mmap.u64; rw [hx]; unfold encIx; rw [encTM_count _ hn, ixCells_length]; omega
  have hcell : ∀ c (hc : c < (ixCells ix).length), cellM xm c = (ixCells ix)[c] := by
    intro c hc; unfold cellM Mmap.u64; rw [hx]; unfold encIx; exact encTM_cell _ hf hc
  have H : ∀ m (hm : m < ix.length), cellM xm (3 * m) = ix[m].1 ∧
      cellM xm (3 * m + 1) = ix[m].2.1 ∧ cellM xm (3 * m + 2) = ix[m].2.2 := by
    intro m hm
    have hl := ixCells_length ix
    obtain ⟨g1, g2, g3⟩ := ixCells_get ix m hm
    refine ⟨?_, ?_, ?_⟩
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g1)
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g2)
    · rw [hcell _ (by omega)]; exact Option.some_inj.1 ((List.getElem?_eq_getElem (by omega)).symm.trans g3)
  have hlook : lookupM xm i = (ix.find? (·.1 == i)).map (·.2) := by
    unfold lookupM
    simp only [hcnt]
    have hm0 : xm.u64 0 = if strictIdsB ix then tabMagicS else tabMagic := by
      unfold Mmap.u64; rw [hx]; unfold encIx
      split <;> exact encTM_magic _ (by assumption) _
    rw [hm0]
    by_cases hs : strictIdsB ix = true
    · simp only [hs, ↓reduceIte, BEq.rfl]
      exact bsearch_eq (cellM xm) i ix (strictIdsB_sound ix hs) H _ 0 _ (Nat.le_refl _) (by omega)
        (fun k _ hk => absurd hk (Nat.not_lt_zero _)) (fun k hk hk2 => absurd hk (by omega))
    · have hb : (tabMagic == tabMagicS) = false := by simpa using hne
      simp only [hs, Bool.false_eq_true, ↓reduceIte, hb]
      exact scanIx_eq (cellM xm) i ix 0 (by simpa using H)
  exact hlook

def textPackBase : Nat := 2^32

/-- The candidate parser is checked against the reference object's actual text
list. It supplies hints only, so a failed check preserves the old read path. -/
def checkedTextSpans (D : RdTables) (c : Nat) : List (Nat × Nat × Nat) :=
  match lookupM D.index c, changeAtMS D.objects D.index c with
  | some (p,n), some o =>
    match R2.textSpans (D.objects.slice p n) with
    | some spans =>
      let values := spans.map fun (x,off,len) => (x,D.objects.slice (p+off) len)
      if values = o.texts then
        if ((o.texts.map (·.1)).foldl monoF (true,none)).1 then
          spans.filterMap fun (x,off,len) =>
            if c < textPackBase && len < textPackBase then
              some (x,p+off,c*textPackBase+len) else none
        else []
      else []
    | none => []
  | _, _ => []

theorem lookup_of_unique_keys (L : List (Nat × ByteArray))
    (h : (L.map (·.1)).Nodup) {x b} (hm : (x,b) ∈ L) : L.lookup x = some b := by
  induction L with
  | nil => cases hm
  | cons q L ih =>
    obtain ⟨qk,qv⟩ := q
    simp only [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.1 hm with he | hm
    · cases he; simp
    · have hn : x ≠ qk := by
        intro e
        exact h.1 (List.mem_map.2 ⟨(x,b),hm,e⟩)
      have hf : (x == qk) = false := beq_eq_false_iff_ne.2 hn
      simpa only [List.lookup_cons,hf] using ih h.2 hm

theorem checkedTextSpans_sound (D : RdTables) (c x off packed : Nat)
    (h : (x,off,packed) ∈ checkedTextSpans D c) :
    packed / textPackBase = c ∧
    (changeAtMS D.objects D.index c).bind (fun o => o.texts.lookup x) =
      some (D.objects.slice off (packed % textPackBase)) := by
  unfold checkedTextSpans at h
  cases hp : lookupM D.index c with
  | none => simp only [hp,List.not_mem_nil] at h
  | some pn =>
    obtain ⟨p,n⟩ := pn
    cases ho : changeAtMS D.objects D.index c with
    | none => simp only [hp,ho,List.not_mem_nil] at h
    | some o =>
      simp only [hp,ho] at h
      cases hs : R2.textSpans (D.objects.slice p n) with
      | none => simp only [hs,List.not_mem_nil] at h
      | some spans =>
        simp only [hs] at h
        split at h
        · next he =>
          split at h
          · next hm =>
            obtain ⟨⟨i,a,k⟩,hi,hv⟩ := List.mem_filterMap.1 h
            split at hv
            · next hb =>
              simp only [Option.some.injEq,Prod.mk.injEq] at hv
              obtain ⟨rfl,rfl,rfl⟩ := hv
              simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
              have hlen : k < textPackBase := hb.2
              have hn : (o.texts.map (·.1)).Nodup :=
                (monoF_pairwise _ true none hm).2.2.imp fun hlt => Nat.ne_of_lt hlt
              have hmem : (i,D.objects.slice (p+a) k) ∈ o.texts := by
                rw [← he]
                exact List.mem_map.2 ⟨(i,a,k),hi,rfl⟩
              have hb0 : 0 < textPackBase := by unfold textPackBase; decide
              have hd : (c*textPackBase+k)/textPackBase = c := by
                rw [Nat.add_comm,Nat.add_mul_div_right _ _ hb0,Nat.div_eq_of_lt hlen]
                omega
              have hr : (c*textPackBase+k)%textPackBase = k := by
                rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hlen]
              exact ⟨hd,by rw [Option.bind_some,hr]; exact lookup_of_unique_keys _ hn hmem⟩
            · cases hv
          · cases h
        · cases h

def textSpanRows (D : RdTables) : List (Nat × Nat × Nat) :=
  D.small.storeOrder.toList.flatMap (checkedTextSpans D)

def mappedTextRd (D : RdTables) (tm : Mmap) (fallback : Nat → Option ByteArray)
    (x : Nat) : Option ByteArray :=
  if D.mono && ownerSorted D.owners then
    match lookupM tm x with
    | some (off,packed) =>
      if ownerOfA D.owners x == some (packed / textPackBase) then
        some (D.objects.slice off (packed % textPackBase))
      else fallback x
    | none => fallback x
  else fallback x

theorem mappedTextRd_eq (D : RdTables) (tm : Mmap) (fallback : Nat → Option ByteArray)
    (ht : fallback = textRead (changeAtMS D.objects D.index) D.small.storeOrder.toList
      D.owners D.mono (ownerSorted D.owners))
    (hx : tm.model = encIx (textSpanRows D))
    (hf : Fits (ixCells (textSpanRows D)))
    (hn : (ixCells (textSpanRows D)).length < 256^8) :
    mappedTextRd D tm fallback = fallback := by
  funext x
  unfold mappedTextRd
  split
  · next hg =>
    rw [lookupM_eq_rows hx hf hn]
    cases hs : (textSpanRows D).find? (·.1 == x) with
    | none => rfl
    | some row =>
      obtain ⟨i,off,packed⟩ := row
      have hm := List.mem_of_find?_eq_some hs
      have hi : i = x := by simpa using List.find?_some hs
      subst i
      obtain ⟨c,_,hc⟩ := List.mem_flatMap.1 hm
      obtain ⟨hpack,hread⟩ := checkedTextSpans_sound D c x off packed hc
      change (if ownerOfA D.owners x == some (packed / textPackBase) then
        some (D.objects.slice off (packed % textPackBase)) else fallback x) = fallback x
      split
      · next how =>
        have hown : ownerOfA D.owners x = some c := by simpa only [hpack,beq_iff_eq] using how
        rw [ht]
        simp only [textRead,hg,ite_true,hown,Option.bind_some]
        exact hread.symm
      · rfl
  · rfl

def storeRdMappedTexts (D : RdTables) (tm : Mmap) : StoreRd :=
  let R := storeRdDiskAll D
  {R with reads := {R.reads with text := mappedTextRd D tm R.reads.text}}

theorem storeRdMappedTexts_eq (D : RdTables) (tm : Mmap)
    (hx : tm.model = encIx (textSpanRows D))
    (hf : Fits (ixCells (textSpanRows D)))
    (hn : (ixCells (textSpanRows D)).length < 256^8) :
    storeRdMappedTexts D tm = storeRdDiskAll D := by
  have ho : (rdDiskAll D).obj = changeAtMS D.objects D.index := by
    change readObjectCache _ (makeObjectCache _ _) = _
    exact readObjectCache_eq _ _
  have ht : (rdDiskAll D).text = textRead (changeAtMS D.objects D.index) D.small.storeOrder.toList
      D.owners D.mono (ownerSorted D.owners) := by
    change textRead (rdDiskAll D).obj _ _ _ _ = _
    rw [ho]
  unfold storeRdMappedTexts storeRdDiskAll
  dsimp only
  rw [mappedTextRd_eq D tm _ ht hx hf hn]

def textOrderStep (s : Bool × Option Nat) (row : Nat × Nat × Nat) : Bool × Option Nat :=
  monoF s row.1

theorem textOrderScan : ∀ (rows : List (Nat × Nat × Nat)) (b : Bool) (prev : Option Nat),
    (rows.foldl textOrderStep (b,prev)).1 =
      (b && rows.head?.all (fun r => prev.all (· < r.1)) && strictIdsB rows)
  | [], b, prev => by simp [strictIdsB]
  | a::rows, b, prev => by
    rw [List.foldl_cons,textOrderScan]
    cases rows with
    | nil => simp [textOrderStep,monoF,strictIdsB]
    | cons q rows => simp [textOrderStep,monoF,strictIdsB,Bool.and_assoc]

theorem textOrderScan_eq (rows : List (Nat × Nat × Nat)) :
    (rows.foldl textOrderStep (true,none)).1 = strictIdsB rows := by
  rw [textOrderScan]
  cases rows <;> simp

#print axioms textOrderScan_eq
#print axioms mappedTextRd_eq
#print axioms storeRdMappedTexts_eq
#print axioms checkedTextSpans_sound
#print axioms lookupM_eq_rows
end Mochi.Disk
