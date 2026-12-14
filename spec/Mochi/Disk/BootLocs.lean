import Mochi.Disk.FootStamp
import Mochi.Impl.Proof.CliIO

set_option maxHeartbeats 1000000

namespace Mochi.Disk
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec

theorem extract_append_bound (ob y : ByteArray) (j n : Nat) (h : n ≤ ob.size) :
    (ob ++ y).extract j n = ob.extract j n := by
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
  simp only [BA.toList_extract, BA.toList_append]
  by_cases hj : j ≤ n
  · rw [List.drop_append_of_le_length (by simpa using (Nat.le_trans hj h)),
      List.take_append_of_le_length (by simp only [List.length_drop,BA.length_toList]; omega)]
  · simp only [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hj),List.take_zero]

theorem decNatB_append_some {ob y : ByteArray} {i n j : Nat}
    (hi : i ≤ ob.size) (hd : BCodec.decNatB ob i = some (n,j)) :
    BCodec.decNatB (ob ++ y) i = some (n,j) := by
  obtain ⟨he,hr⟩ := decNatB_drop ob i hi
  rw [he] at hd
  obtain ⟨⟨m,r⟩,hm,hv⟩ := Option.map_eq_some_iff.1 hd
  cases hv
  obtain ⟨he',_⟩ := decNatB_drop (ob ++ y) i (by simp; omega)
  rw [he', BA.toList_append, List.drop_append_of_le_length (by simpa using hi),
    Mochi.Impl.Cli.decNat_append hm]
  simp only [Option.map_some, ByteArray.size_append, List.length_append, BA.length_toList]
  congr 2
  omega

theorem unframeLocB_append_some {ob y : ByteArray} {i j n k : Nat}
    (h : unframeLocB ob i = some ((j,n),k)) :
    unframeLocB (ob ++ y) i = some ((j,n),k) := by
  have hu : unframeB ob i = some (ob.extract j (j+n),k) := by rw [unframeB_loc,h]; rfl
  obtain ⟨hi,hk⟩ := unframeB_lt hu
  have hend := unframeLocB_end h
  unfold unframeLocB at h ⊢
  cases hd : BCodec.decNatB ob i with
  | none => simp [hd] at h
  | some nj =>
    obtain ⟨a,b⟩ := nj
    simp only [hd] at h
    split at h
    · next hc =>
      cases h
      rw [decNatB_append_some (Nat.le_trans (Nat.le_of_lt hi) hk) hd]
      dsimp only
      rw [extract_append_bound ob y (j+n) (j+n+8) (by omega),
        extract_append_bound ob y j (j+n) (by omega)]
      rw [if_pos hc]
    · cases h

theorem locsB_none {ob : ByteArray} {i : Nat} (h : unframeLocB ob i = none) :
    readLocsB ob i = [] := by
  rw [readLocsB]
  split
  · rename_i q k h'; rw [h] at h'; cases h'
  · rfl

theorem locsB_some {ob : ByteArray} {i k : Nat} {q : Nat × Nat}
    (h : unframeLocB ob i = some (q,k)) :
    readLocsB ob i = q :: readLocsB ob k := by
  rw [readLocsB]
  split
  · rename_i q' k' h'; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'

theorem framesB_none {ob : ByteArray} {i : Nat} (h : unframeB ob i = none) :
    readFramesB ob i = ([],i) := by
  rw [readFramesB]
  split
  · rename_i q k h'; rw [h] at h'; cases h'
  · rfl

theorem framesB_some {ob : ByteArray} {i k : Nat} {q : ByteArray}
    (h : unframeB ob i = some (q,k)) :
    readFramesB ob i = (q :: (readFramesB ob k).1, (readFramesB ob k).2) := by
  rw [readFramesB]
  split
  · rename_i q' k' h'; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'

theorem readLocsB_append_of_end (ob y : ByteArray) (i : Nat)
    (hi : i ≤ ob.size) (he : (readFramesB ob i).2 = ob.size) :
    readLocsB (ob ++ y) i = readLocsB ob i ++ readLocsB (ob ++ y) ob.size := by
  cases hu : unframeLocB ob i with
  | none =>
    have hb : unframeB ob i = none := by rw [unframeB_loc,hu]; rfl
    rw [framesB_none hb] at he
    dsimp only at he
    rw [locsB_none hu, he]
    rfl
  | some qk =>
    obtain ⟨⟨j,n⟩,k⟩ := qk
    have hb : unframeB ob i = some (ob.extract j (j+n),k) := by rw [unframeB_loc,hu]; rfl
    obtain ⟨hik,hk⟩ := unframeB_lt hb
    have he' : (readFramesB ob k).2 = ob.size := by
      simpa only [framesB_some hb] using he
    rw [locsB_some (unframeLocB_append_some hu),locsB_some hu,List.cons_append]
    congr 1
    exact readLocsB_append_of_end ob y k hk he'
termination_by ob.size-i

theorem framesEnd_of_valid {ob : ByteArray} (hv : validB ob = true) :
    (readFramesB ob 0).2 = ob.size := by
  have he := (validB_iff ob).1 hv
  have ht : (readFrames ob.toList).2 = [] := by
    conv => lhs; rw [← he]
    exact congrArg Prod.snd (readFrames_frames _)
  obtain ⟨hr,hbound⟩ := readFramesB_eq ob 0 (Nat.zero_le _)
  have hs := congrArg Prod.snd hr
  simp only [List.drop_zero,ht] at hs
  have hl := congrArg List.length hs
  simp only [List.length_drop,BA.length_toList,List.length_nil] at hl
  omega

theorem objLocs_append {ob : ByteArray} (hv : validB ob = true) (y : ByteArray) :
    objLocs (ob ++ y) = objLocs ob ++ locsFrom (ob ++ y) ob.size := by
  have hm : (readLocsB ob 0).map (fun q =>
      (objHashB ((ob ++ y).extract q.1 (q.1+q.2)),q.1,q.2)) = objLocs ob := by
    unfold objLocs
    apply List.map_congr_left
    intro q hq
    have hbound := readLocsB_bound ob 0 q hq
    rw [extract_append_bound ob y q.1 (q.1+q.2) hbound]
  unfold objLocs
  rw [readLocsB_append_of_end ob y 0 (Nat.zero_le _) (framesEnd_of_valid hv),List.map_append]
  exact congrArg (fun xs => xs ++ locsFrom (ob ++ y) ob.size) hm

theorem extract_tail_append (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Mochi.Impl.Fast.ByteArray.eq_iff_toList.2
  simp only [BA.toList_extract,BA.toList_append,ByteArray.size_append]
  rw [List.drop_append_of_le_length (by simp),List.drop_of_length_le (by simp)]
  simpa only [Nat.add_sub_cancel_left,List.nil_append,BA.length_toList] using (show b.toList.take b.toList.length = b.toList from List.take_length)

/-- Extend the exact cached locator and change index, reading only new frames
and new log records. The shell checks the covered prefixes before calling it. -/
def locsIxMemo (ob lb : ByteArray) (oldObj oldLog : Nat)
    (L : List (Cli.Hash × Nat × Nat)) (ix : List (ChangeId × Nat × Nat)) :
    List (Cli.Hash × Nat × Nat) × List (ChangeId × Nat × Nat) :=
  let L' := L ++ locsFrom ob oldObj
  let rs := (readRecords Codec.bytes (lb.extract oldLog lb.size).toList).1.getD []
  (L', ix ++ ixWithB ob L' rs)

/-- Both retained components equal the original whole-file builder. Prefix
canonicality is established when the cache is written; resolution is the old
successful-load obligation, already proved by resolved_load. -/
theorem locsIxMemo_eq (ob y lb z : ByteArray)
    (L : List (Cli.Hash × Nat × Nat)) (ix : List (ChangeId × Nat × Nat))
    (rs rs' : List (Record Cli.Hash))
    (hv : validB ob = true) (hL : L = objLocs ob) (hx : ix = ixL ob lb)
    (hr : readRecords Codec.bytes lb.toList = (some rs,true))
    (hr' : readRecords Codec.bytes z.toList = (some rs',true))
    (hres : Resolved (readFrames ob.toList).1 rs) :
    locsIxMemo (ob ++ y) (lb ++ z) ob.size lb.size L ix = locsIx (ob ++ y) (lb ++ z) := by
  subst L ix
  have hrec : readRecords Codec.bytes (lb ++ z).toList = (some (rs ++ rs'),true) := by
    rcases he : readFrames lb.toList with ⟨ps,t⟩
    rcases he' : readFrames z.toList with ⟨qs,u⟩
    have h0 := hr
    have h1 := hr'
    simp only [readRecords,he,Prod.mk.injEq] at h0
    simp only [readRecords,he',Prod.mk.injEq] at h1
    have ht : t = [] := List.isEmpty_iff.1 h0.2
    have hu : u = [] := List.isEmpty_iff.1 h1.2
    unfold readRecords
    rw [BA.toList_append,readFrames_append_clean _ _ (by rw [he,ht]),he,he']
    simp only [List.mapM_append,h0.1,h1.1,ht,hu]
    rfl
  have hl := objLocs_append hv y
  unfold locsIxMemo locsIx
  rw [extract_tail_append, hr']
  simp only [Option.getD_some]
  rw [← hl,hrec]
  simp only [Option.getD_some]
  refine Prod.ext (by rfl) ?_
  rw [ixWithB_eq,ixWithB_eq,ixL,ixOf,hr]
  simp only [Option.getD_some]
  rw [hl,ixWith_extend (LOK_base ob) hres]

#print axioms locsIxMemo_eq
#print axioms objLocs_append
end Mochi.Disk
