import Mochi.Remote.HeadCkW

/-!
# The checkpoint as a stream of files (C27-R-clone: client memory near the checkpoint's size)

`ckB` sends the checkpoint as one value: a client decodes all of it, then builds every file,
holding the whole checkpoint as lists and maps (Cove: 355 MB for 45 MB). The stream sends the
same content as frames (`BCodec.barr`: a length, then the bytes): a header, the tree's ops (kept
on disk by the client, not decoded: on Cove 11 MB of ops with their pasts), then one frame per
live file holding its path and its lines with their texts. A client writes each file as its frame
arrives and keeps nothing else.

* `streamB st fl`: the stream; `streamB_toList`: it is the frames of `payloads st fl`.
* `unframes`: the frames of a byte list, in order; `unframes_frames`: it gives back the payloads.
* `hdrB`, `recB`: the payloads' codecs, each decoded whole (`hdr_roundtrip`, `rec_roundtrip`).
* `streamFiles_eq`: the files the records give are `cloneFiles (ckOf st (Fp.of st))` for
  `Flat.of st`, so (`cloneFiles_eq`) main's bytes.

`.mochi/headck` of a head clone is this stream.
-/

namespace Mochi.Remote.HeadCk

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Flat
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.LogF

/-- The header: the fingerprint, `main`, the id counters, and how many files follow the tree. -/
structure Hdr where
  fp : Fp
  main : List ChangeId
  nextId : Nat
  nextChange : ChangeId
  count : Nat
  deriving Inhabited

/-- A file: inode, path, and its lines with their texts (`none`: conflicted, or a text missing). -/
abbrev Rec := Nat × List String × Option (List (Nat × ByteArray))

def hdrC : Codec Hdr :=
  Codec.iso (Codec.prod fpC (Codec.prod (Codec.list Codec.nat) (Codec.prod Codec.nat (Codec.prod Codec.nat Codec.nat))))
    (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩) (fun h => (h.fp, h.main, h.nextId, h.nextChange, h.count))
    fun _ => rfl

def hdrB : BCodec hdrC :=
  BCodec.iso (BCodec.prod fpB (BCodec.prod (BCodec.list BCodec.nat) (BCodec.prod BCodec.nat
      (BCodec.prod BCodec.nat BCodec.nat)))) _ _ _

def recC : Codec Rec :=
  Codec.prod Codec.nat (Codec.prod pathC (Codec.option (Codec.list (Codec.prod Codec.nat Codec.barr))))

def recB : BCodec recC :=
  BCodec.prod BCodec.nat (BCodec.prod pathB (BCodec.option (BCodec.list (BCodec.prod BCodec.nat BCodec.barr))))

theorem empty_toList (n : Nat) : (ByteArray.emptyWithCapacity n).toList = [] := by rw [BA.toList_eq]; rfl

theorem hdr_roundtrip (h : Hdr) : hdrB.decode (hdrB.enc h (ByteArray.emptyWithCapacity 0)) = some h := by
  rw [BCodec.decode_eq, hdrB.enc_ok, empty_toList, List.nil_append, Codec.decode_encode]

theorem rec_roundtrip (r : Rec) : recB.decode (recB.enc r (ByteArray.emptyWithCapacity 0)) = some r := by
  rw [BCodec.decode_eq, recB.enc_ok, empty_toList, List.nil_append, Codec.decode_encode]

def treeB : BCodec (Codec.list topC) := BCodec.list topB

theorem tree_roundtrip (t : List Tree.Op) : treeB.decode (treeB.enc t (ByteArray.emptyWithCapacity 0)) = some t := by
  rw [BCodec.decode_eq, treeB.enc_ok, empty_toList, List.nil_append, Codec.decode_encode]

/-! ## The server -/

/-- A live file's record. -/
def recOf (st : FState) (fl : Flat) (x : Nat × List String) : Rec :=
  (x.1, x.2, (fl.docs.getD x.1 none).bind fun d => d.mapM fun i => st.texts[i]?.map (i, ·))

def hdrOf (st : FState) (fl : Flat) : Hdr :=
  ⟨Fp.of st, st.main.toList, st.nextId, st.nextChange, (fl.fs.getD []).length⟩

/-- The payloads: the header, the tree, then each live file. -/
def payloads (st : FState) (fl : Flat) : List ByteArray :=
  hdrB.enc (hdrOf st fl) (ByteArray.emptyWithCapacity 0) :: treeB.enc (srcH st).tree (ByteArray.emptyWithCapacity 0) ::
    (fl.fs.getD []).map fun x => recB.enc (recOf st fl x) (ByteArray.emptyWithCapacity 0)

/-- The stream: each file's frame written as it is made. -/
def streamB (st : FState) (fl : Flat) : ByteArray :=
  (fl.fs.getD []).foldl (fun b x => BCodec.barr.enc (recB.enc (recOf st fl x) (ByteArray.emptyWithCapacity 0)) b)
    (BCodec.barr.enc (treeB.enc (srcH st).tree (ByteArray.emptyWithCapacity 0))
      (BCodec.barr.enc (hdrB.enc (hdrOf st fl) (ByteArray.emptyWithCapacity 0)) (ByteArray.emptyWithCapacity 1048576)))

theorem foldl_frames {α : Type} (g : α → ByteArray) : ∀ (l : List α) (b : ByteArray),
    (l.foldl (fun b x => BCodec.barr.enc (g x) b) b).toList = b.toList ++ (l.map g).flatMap Codec.barr.enc
  | [], b => by simp
  | x :: l, b => by
    rw [List.foldl_cons, foldl_frames g l, BCodec.barr.enc_ok]; simp [List.append_assoc]

theorem streamB_toList (st : FState) (fl : Flat) :
    (streamB st fl).toList = (payloads st fl).flatMap Codec.barr.enc := by
  unfold streamB payloads
  rw [foldl_frames, BCodec.barr.enc_ok, BCodec.barr.enc_ok, empty_toList]
  simp

/-! ## Framing -/

/-- The frames of a byte list, in order (`none`: a torn frame). -/
def unframes : Nat → Bytes → Option (List ByteArray)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, b => do
    let (p, r) ← Codec.barr.dec b
    let ps ← unframes n r
    pure (p :: ps)

theorem unframes_frames : ∀ (ps : List ByteArray) (n : Nat), ps.length ≤ n →
    unframes n (ps.flatMap Codec.barr.enc) = some ps
  | [], n, _ => by cases n <;> rfl
  | p :: ps, n + 1, h => by
    have hp : Codec.barr.enc p ≠ [] := by
      simp only [Codec.barr, Codec.iso, Codec.bytes]
      unfold Codec.encNat; split <;> simp
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hp
    have hd := Codec.barr.dec_enc p (ps.flatMap Codec.barr.enc)
    rw [List.flatMap_cons, hy, List.cons_append]
    rw [hy, List.cons_append] at hd
    simp only [unframes, hd, Option.bind_eq_bind, Option.bind_some,
      unframes_frames ps n (by simp at h; omega), Option.pure_def]

/-! ## The files -/

/-- The path and bytes a record gives. -/
def fileOfRec (r : Rec) : List String × Option ByteArray :=
  (r.2.1, r.2.2.map fun ls => WsNewB.joinB (ls.map (·.2)))

/-- `fileOfRec`, each file's bytes written into an array of its final size. -/
def fileOfRecB (r : Rec) : List String × Option ByteArray :=
  (r.2.1, r.2.2.map fun ls =>
    let n := ls.foldl (fun n x => n + x.2.size + 1) 0
    WsNewB.pushJoin (ls.map (·.2)) (ByteArray.emptyWithCapacity n))

theorem fileOfRecB_eq (r : Rec) :
    (fileOfRecB r).1 = (fileOfRec r).1 ∧
      (fileOfRecB r).2.map ByteArray.toList = (fileOfRec r).2.map ByteArray.toList := by
  refine ⟨rfl, ?_⟩
  obtain ⟨_, _, o⟩ := r
  cases o with
  | none => rfl
  | some ls =>
    simp only [fileOfRecB, fileOfRec, Option.map_some, Option.some.injEq]
    rw [WsNewB.pushJoin_toList, empty_toList, List.nil_append]

theorem mapM_pair (T : Std.HashMap Nat ByteArray) : ∀ d : List Nat,
    (d.mapM fun i => T[i]?.map (i, ·)).map (fun ls => ls.map (·.2)) = d.mapM fun i => T[i]?
  | [] => rfl
  | x :: d => by
    simp only [List.mapM_cons, ← mapM_pair T d]
    cases T[x]? <;> cases (d.mapM fun i => T[i]?.map (i, ·)) <;> rfl

theorem texts_mapOf (st : FState) (fp : Fp) {f : Nat} (hf : f ∈ (liveOf st).map (·.1)) {d : Lines.Doc}
    (hd : (srcH st).doc f = some d) {x : Nat} (hx : x ∈ d) :
    (mapOf (ckOf st fp).texts)[x]? = st.texts[x]? := by
  have h := ckText st fp hf hd hx
  simp only [ckSrc, srcH] at h
  cases h1 : (mapOf (ckOf st fp).texts)[x]? <;> cases h2 : st.texts[x]? <;> simp_all
  exact BA.toList_inj h

/-- **The files of the stream are the clone's files**, so main's bytes (`cloneFiles_eq`). -/
theorem streamFiles_eq (st : FState) :
    ((Flat.of st).fs.getD []).map (fun x => fileOfRec (recOf st (Flat.of st) x)) =
      cloneFiles (ckOf st (Fp.of st)) := by
  have hfs : ((Flat.of st).fs.getD []) = liveOf st := rfl
  have hc : (ckOf st (Fp.of st)).files = (liveOf st).map fun x => (x.1, x.2, (srcH st).doc x.1) := rfl
  unfold cloneFiles
  rw [hfs, hc, List.map_map]
  apply List.map_congr_left
  intro x hx
  have hf : x.1 ∈ (liveOf st).map (·.1) := List.mem_map_of_mem hx
  have hd : (Flat.of st).docs.getD x.1 none = (srcH st).doc x.1 := by
    unfold liveOf at hx
    cases h : Repo.files (srcH st) with
    | none => rw [h] at hx; simp at hx
    | some fs => rw [h] at hx; exact docs_live st h (List.mem_map_of_mem hx)
  simp only [fileOfRec, recOf, hd, Function.comp_apply, Prod.mk.injEq, true_and]
  cases hdd : (srcH st).doc x.1 with
  | none => rfl
  | some d =>
    simp only [Option.bind_some]
    have hm : (d.mapM fun i => (mapOf (ckOf st (Fp.of st)).texts)[i]?) = d.mapM fun i => st.texts[i]? :=
      HeadCk.mapM_congr' d (fun i hi => texts_mapOf st (Fp.of st) hf hdd hi)
    rw [hm, ← mapM_pair st.texts d, Option.map_map]
    rfl

/-- `GET /api/headck?stream`. -/
def isCkStream (h : Http.Head) : Bool :=
  h.method == "GET" && h.target == "/api/headck?stream"

def ckStreamEndpoint (url : String) : String := ckEndpoint url ++ "?stream"

/-- The reply to `GET /api/headck?stream` for a snapshot. -/
def ckStreamReplyB (S : Snap) (fl : Flat) : ByteArray :=
  match S.st with
  | .ok st => responseB 200 "application/octet-stream" (streamB st fl)
  | .error e => responseB 500 "text/plain; charset=utf-8" (e ++ "\n").toUTF8

end Mochi.Remote.HeadCk
