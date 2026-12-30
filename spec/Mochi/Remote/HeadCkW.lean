import Mochi.Remote.HeadCk
import Mochi.Remote.Flat
import Mochi.Remote.WsNewB
import Mochi.Impl.Fast.CkptB

/-!
# The checkpoint on the wire, and the files a clone writes (C27-R-clone, C4)

* `ckC`, `ckB`: its codec, as a list codec and as a `ByteArray` codec built from the same
  pieces (`BCodec.lean`: they agree on every input); `ckB_roundtrip`.
* `ckOfFl st fl`: the checkpoint from the flattened lines the daemon keeps (`Remote.Flat`),
  without flattening again; `ckOfFl_eq`: for `Flat.of st` it is `ckOf st (Fp.of st)`.
* `ckBody st fl`: the reply's body; `ckBody_ok`: it decodes to `ckOf st (Fp.of st)`.
* `cloneFiles ck`: each live file's path and bytes (`none`: conflicted), joined from the
  checkpoint's texts as arrays; `cloneFiles_eq`: for `ckOf st fp` they are `Views.raws (srcH st)`,
  the bytes `mochi forge raws` gives for main.
-/

namespace Mochi.Remote.HeadCk

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Remote.Flat
open Mochi.Forge Mochi.Forge.Api Mochi.Forge.LogF

/-! ## Codec -/

def fpC : Codec Fp :=
  Codec.iso (Codec.prod Codec.nat Codec.nat) (fun (a, b) => ⟨a, b⟩) (fun f => (f.changes, f.landed)) fun _ => rfl

def fileC : Codec (Nat × List String × Option Lines.Doc) :=
  Codec.prod Codec.nat (Codec.prod pathC (Codec.option (Codec.list Codec.nat)))

def ckC : Codec HeadCk :=
  Codec.iso (Codec.prod fpC (Codec.prod (Codec.list Codec.nat) (Codec.prod Codec.nat (Codec.prod Codec.nat
      (Codec.prod (Codec.list topC) (Codec.prod (Codec.list fileC) (Codec.list (Codec.prod Codec.nat Codec.barr))))))))
    (fun (a, b, c, d, e, f, g) => ⟨a, b, c, d, e, f, g⟩)
    (fun k => (k.fp, k.main, k.nextId, k.nextChange, k.tree, k.files, k.texts)) fun _ => rfl

def topB : BCodec topC := BCodec.iso (BCodec.prod BCodec.nat (BCodec.prod trawB (BCodec.list BCodec.nat))) _ _ _

def fpB : BCodec fpC := BCodec.iso (BCodec.prod BCodec.nat BCodec.nat) _ _ _

def fileB : BCodec fileC :=
  BCodec.prod BCodec.nat (BCodec.prod pathB (BCodec.option (BCodec.list BCodec.nat)))

def ckB : BCodec ckC :=
  BCodec.iso (BCodec.prod fpB (BCodec.prod (BCodec.list BCodec.nat) (BCodec.prod BCodec.nat (BCodec.prod BCodec.nat
      (BCodec.prod (BCodec.list topB) (BCodec.prod (BCodec.list fileB)
        (BCodec.list (BCodec.prod BCodec.nat BCodec.barr)))))))) _ _ _

theorem ckB_roundtrip (ck : HeadCk) (buf : ByteArray) (h : buf.toList = []) :
    ckB.decode (ckB.enc ck buf) = some ck := by
  rw [BCodec.decode_eq, ckB.enc_ok, h, List.nil_append, Codec.decode_encode]

/-! ## The server: from the flattened lines -/

/-- `ckOf`, each live file's lines read from `fl.docs`. -/
def ckOfFl (st : FState) (fl : Flat) : HeadCk :=
  let fs := fl.fs.getD []
  let ids := fs.flatMap fun x => (fl.docs.getD x.1 none).getD []
  ⟨Fp.of st, st.main.toList, st.nextId, st.nextChange, (srcH st).tree,
    fs.map (fun x => (x.1, x.2, fl.docs.getD x.1 none)),
    ids.filterMap fun x => st.texts[x]?.map (x, ·)⟩

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ (l : List α) (_ : ∀ x ∈ l, f x = g x),
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr' l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem ckOfFl_eq (st : FState) : ckOfFl st (Flat.of st) = ckOf st (Fp.of st) := by
  have hfs : ((Flat.of st).fs.getD []) = liveOf st := rfl
  have hd : ∀ x ∈ liveOf st, (Flat.of st).docs.getD x.1 none = (srcH st).doc x.1 := by
    intro x hx
    unfold liveOf at hx
    cases h : Repo.files (srcH st) with
    | none => rw [h] at hx; simp at hx
    | some fs =>
      rw [h] at hx
      exact docs_live st h (List.mem_map_of_mem hx)
  unfold ckOfFl ckOf
  rw [hfs]
  simp only
  rw [List.map_congr_left (fun x hx => by rw [hd x hx]),
    flatMap_congr' (liveOf st) (fun x hx => by rw [hd x hx])]

/-- The body of the reply to `GET /api/headck`. -/
def ckBody (st : FState) (fl : Flat) : ByteArray := ckB.enc (ckOfFl st fl) (ByteArray.emptyWithCapacity 1048576)

theorem ckBody_ok (st : FState) : ckB.decode (ckBody st (Flat.of st)) = some (ckOf st (Fp.of st)) := by
  unfold ckBody
  rw [ckB_roundtrip _ _ (by rw [BA.toList_eq]; rfl), ckOfFl_eq]

/-- The reply to `GET /api/headck` for a snapshot. -/
def ckReplyB (S : Snap) (fl : Flat) : ByteArray :=
  match S.st with
  | .ok st => responseB 200 "application/octet-stream" (ckBody st fl)
  | .error e => responseB 500 "text/plain; charset=utf-8" (e ++ "\n").toUTF8

/-! ## The client: the files of main -/

/-- Each live file's path and bytes, from a checkpoint (`none`: conflicted). -/
def cloneFiles (ck : HeadCk) : List (List String × Option ByteArray) :=
  let T := mapOf ck.texts
  ck.files.map fun x => (x.2.1, x.2.2.bind fun d => (d.mapM fun i => T[i]?).map WsNewB.joinB)

theorem mapM_map_opt {α β γ : Type} (g : α → Option β) (h : β → γ) : ∀ l : List α,
    (l.mapM fun x => (g x).map h) = (l.mapM g).map (List.map h)
  | [] => rfl
  | x :: l => by
    simp only [List.mapM_cons, mapM_map_opt g h l]
    cases g x <;> cases l.mapM g <;> rfl

/-- **The files a clone writes are main's bytes** (`Views.raws`, as `mochi forge raws`). -/
theorem cloneFiles_eq (st : FState) (fp : Fp) :
    (cloneFiles (ckOf st fp)).map (fun x => (x.1, x.2.map ByteArray.toList)) = Views.raws (srcH st) := by
  unfold cloneFiles Views.raws
  have hl : ((Repo.files (srcH st)).getD []) = liveOf st := rfl
  have hc : (ckOf st fp).files = (liveOf st).map fun x => (x.1, x.2, (srcH st).doc x.1) := rfl
  rw [hl, List.map_map]
  generalize hT : mapOf (ckOf st fp).texts = T
  rw [hc, List.map_map]
  apply List.map_congr_left
  intro x hx
  have hf : x.1 ∈ (liveOf st).map (·.1) := List.mem_map_of_mem hx
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  unfold Views.rawOf
  cases hd : (srcH st).doc x.1 with
  | none => rfl
  | some d =>
    have ht : ∀ i ∈ d, T[i]?.map ByteArray.toList = (srcH st).text i :=
      fun i hi => by simpa only [← hT, ckSrc] using ckText st fp hf hd hi
    have hm : (d.mapM fun i => (srcH st).text i) =
        (d.mapM fun i => T[i]?).map (List.map ByteArray.toList) := by
      rw [← mapM_map_opt]; exact (HeadCk.mapM_congr' d (fun i hi => ht i hi)).symm
    simp only [Option.bind_some, bind, Option.bind]
    rw [hm]
    cases (d.mapM fun i => T[i]?) with
    | none => rfl
    | some bs => simp [WsNewB.joinB_toList, pure]

/-! ## The endpoint -/

/-- `GET /api/headck` (proxied with the rest of `/api/`). -/
def isCkGet (h : Http.Head) : Bool := h.method == "GET" && (h.target.splitOn "?").headD "" == "/api/headck"

def ckEndpoint (url : String) : String :=
  (if url.endsWith "/" then url.dropEnd 1 |>.toString else url) ++ "/api/headck"

/-- Where a head clone keeps the checkpoint it was made from. -/
def headckFile : String := ".mochi/headck"

/-- A path a clone may write: relative, no empty, `.` or `..` component, nothing under `.mochi`. -/
def safePath (p : List String) : Bool :=
  !p.isEmpty && p.all (fun c => c != "" && c != "." && c != ".." && !c.contains '/' && !c.contains '\\') &&
    p.head? != some ".mochi"

#guard safePath ["kitty", "screen.c"]
#guard !safePath ["..", "etc", "passwd"]
#guard !safePath [".mochi", "objects"]
#guard !safePath []

end Mochi.Remote.HeadCk
