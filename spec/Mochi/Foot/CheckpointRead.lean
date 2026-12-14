import Mochi.Foot.KeyRead
import Mochi.Remote.HeadCkS

namespace Mochi.Foot.CheckpointRead
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.HeadCk
open Mochi.Forge Mochi.Forge.LogF

def source (R : Rd) : Repo.Src := ReplyRd.src R []

theorem source_eq {R : Rd} {st : FState} (h : R.Agrees st) : source R = srcH st := by
  rw [source,ReplyRd.src_eq h]
  rfl

def fp (R : Rd) : Fp := ⟨R.storeOrder.size,R.main.size⟩

theorem fp_eq {R : Rd} {st : FState} (h : R.Agrees st) : fp R = Fp.of st := by
  simp only [fp,Fp.of,h.storeOrder,h.main]

def ck (R : Rd) : HeadCk :=
  let src := source R
  let fs := (Repo.files src).getD []
  let ids := fs.flatMap fun x => (src.doc x.1).getD []
  ⟨fp R,R.main.toList,R.nextId,R.nextChange,src.tree,
    fs.map (fun x => (x.1,x.2,src.doc x.1)),
    ids.filterMap fun x => (R.text x).map (x,·)⟩

theorem ck_eq {R : Rd} {st : FState} (h : R.Agrees st) : ck R = ckOf st (Fp.of st) := by
  simp only [ck,ckOf,HeadCk.liveOf,source_eq h,fp_eq h,h.main,h.nextId,h.nextChange,h.text]

def rec (R : Rd) (x : Nat × List String) : Rec :=
  (x.1,x.2,((source R).doc x.1).bind fun ids => ids.mapM fun i => (R.text i).map (i,·))

theorem rec_eq {R : Rd} {st : FState} (h : R.Agrees st) (x : Nat × List String)
    (hx : x ∈ HeadCk.liveOf st) : rec R x = recOf st (Flat.Flat.of st) x := by
  have hd : (Flat.Flat.of st).docs.getD x.1 none = (srcH st).doc x.1 := by
    unfold HeadCk.liveOf at hx
    cases hf : Repo.files (srcH st) with
    | none => rw [hf] at hx; simp at hx
    | some fs => rw [hf] at hx; exact Flat.docs_live st hf (List.mem_map_of_mem hx)
  simp only [rec,recOf,hd,source_eq h,h.text]

def hdr (R : Rd) : Hdr :=
  ⟨fp R,R.main.toList,R.nextId,R.nextChange,((Repo.files (source R)).getD []).length⟩

theorem hdr_eq {R : Rd} {st : FState} (h : R.Agrees st) : hdr R = hdrOf st (Flat.Flat.of st) := by
  simp only [hdr,hdrOf,fp_eq h,h.main,h.nextId,h.nextChange,source_eq h]
  rfl

def frames (R : Rd) : List ByteArray :=
  hdrB.enc (hdr R) (ByteArray.emptyWithCapacity 0) ::
  treeB.enc (source R).tree (ByteArray.emptyWithCapacity 0) ::
    ((Repo.files (source R)).getD []).map fun x => recB.enc (rec R x) (ByteArray.emptyWithCapacity 0)

theorem frames_eq {R : Rd} {st : FState} (h : R.Agrees st) :
    frames R = payloads st (Flat.Flat.of st) := by
  simp only [frames,payloads,hdr_eq h,source_eq h]
  congr 2
  change (HeadCk.liveOf st).map _ = (HeadCk.liveOf st).map _
  apply List.map_congr_left
  intro x hx
  rw [rec_eq h x hx]

def stream (R : Rd) : ByteArray :=
  (frames R).foldl (fun b x => BCodec.barr.enc x b) (ByteArray.emptyWithCapacity 1048576)

theorem stream_eq {R : Rd} {st : FState} (h : R.Agrees st) : stream R = streamB st (Flat.Flat.of st) := by
  apply BA.toList_inj
  unfold stream
  rw [foldl_frames (fun x => x),empty_toList,List.nil_append]
  change (List.map id (frames R)).flatMap _ = _
  rw [List.map_id,frames_eq h,streamB_toList]

def reply (R : Rd) : ByteArray :=
  responseB 200 "application/octet-stream" (ckB.enc (ck R) (ByteArray.emptyWithCapacity 1048576))

theorem reply_eq {R : Rd} {st : FState} (h : R.Agrees st) :
    reply R = ckReplyB ⟨[],[],.ok st⟩ (Flat.Flat.of st) := by
  simp only [reply,ckReplyB,ckBody,ckOfFl_eq,ck_eq h]

def replyStream (R : Rd) : ByteArray := responseB 200 "application/octet-stream" (stream R)

theorem replyStream_eq {R : Rd} {st : FState} (h : R.Agrees st) :
    replyStream R = ckStreamReplyB ⟨[],[],.ok st⟩ (Flat.Flat.of st) := by
  simp only [replyStream,ckStreamReplyB,stream_eq h]

end Mochi.Foot.CheckpointRead
