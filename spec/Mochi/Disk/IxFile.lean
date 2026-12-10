import Mochi.Disk.ChangeIx

/-!
# C27 S1b: the change index as files, extended per landing

The index of `ChangeIx` (`ixOf`) is made once and then kept: a landing appends
frames to `.mochi/objects` and records to `.mochi/log`, and the index grows by
the new frames' locations and the new records' entries, without reading the
old objects again.

* `LOK ob L fs`: the object locator `L` finds, for each hash, exactly the bytes
  of the first frame `fs` holds with that hash, and points inside the file.
  `LOK_base`: `objLocs ob` is one. `LOK_extend`: appending any bytes `y` to a
  file that recovery keeps as it is (`validB`, checked at every boot) keeps it,
  with the locations of the new frames (`locsFrom`) appended.
* `changeAt_with`: reading through `ixWith ob L rs` is `changesSpec fs rs`.
* `ixWith_extend`: the index of the grown files is the old index followed by
  the new records' entries, when every old submit names a stored object
  (`Resolved`, which holds after any successful load: `resolved_load`).
* `ix_step`: so after a landing, reading through the extended index is the
  grown store's loaded state (`changes_load`).
* `readLocs_enc`, `readIx_enc`: the files' encoding reads back exactly what was
  written, and appending entries appends bytes.
-/

namespace Mochi.Disk

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Codec

/-! ## Locations -/

/-- The payload bytes an entry points at. -/
def slice (ob : ByteArray) (x : Cli.Hash × Nat × Nat) : Bytes := (ob.extract x.2.1 (x.2.1 + x.2.2)).toList

/-- Each frame's hash and payload position, from position `k`. -/
def locsFrom (ob : ByteArray) (k : Nat) : List (Cli.Hash × Nat × Nat) :=
  (readLocsB ob k).map fun q => (objHashB (ob.extract q.1 (q.1 + q.2)), q.1, q.2)

theorem objLocs_eq (ob : ByteArray) : objLocs ob = locsFrom ob 0 := rfl

theorem unframeLocB_end {arr : ByteArray} {i j n k : Nat} (h : unframeLocB arr i = some ((j, n), k)) :
    j + n + 8 = k := by
  unfold unframeLocB at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem readLocsB_bound (arr : ByteArray) (i : Nat) : ∀ q ∈ readLocsB arr i, q.1 + q.2 ≤ arr.size := by
  rw [readLocsB]
  split
  · rename_i q k h
    have hu : unframeB arr i = some (arr.extract q.1 (q.1 + q.2), k) := by rw [unframeB_loc, h]; rfl
    have hk := unframeB_lt hu
    have he : q.1 + q.2 + 8 = k := unframeLocB_end (by rw [h])
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact readLocsB_bound arr k x hx
  · intro x hx; cases hx
termination_by arr.size - i
decreasing_by
  all_goals (have := unframeB_lt (by assumption); omega)

theorem locsFrom_bound (ob : ByteArray) (k : Nat) : ∀ x ∈ locsFrom ob k, x.2.1 + x.2.2 ≤ ob.size := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact readLocsB_bound ob k q hq

theorem locsFrom_find (ob : ByteArray) (k : Nat) (hk : k ≤ ob.size) (h : Cli.Hash) :
    ((locsFrom ob k).find? (·.1 == h)).map (slice ob) =
      ((readFrames (ob.toList.drop k)).1).find? (fun b => objHash b = h) := by
  have e : (readFrames (ob.toList.drop k)).1 =
      (readLocsB ob k).map (fun q => (ob.extract q.1 (q.1 + q.2)).toList) := by
    have h1 := (readFramesB_eq ob k hk).1
    rw [← h1, ← readLocsB_eq, List.map_map]
    rfl
  rw [e]
  unfold locsFrom
  rw [List.find?_map, List.find?_map]
  have hp : ((fun x : Cli.Hash × Nat × Nat => x.1 == h) ∘ fun q : Nat × Nat =>
      (objHashB (ob.extract q.1 (q.1 + q.2)), q.1, q.2)) =
      ((fun b => decide (objHash b = h)) ∘ fun q : Nat × Nat => (ob.extract q.1 (q.1 + q.2)).toList) := by
    funext q
    simp only [Function.comp, objHashB_eq]
    rw [Bool.eq_iff_iff]
    simp
  rw [hp]
  cases (readLocsB ob k).find? ((fun b => decide (objHash b = h)) ∘
      fun q : Nat × Nat => (ob.extract q.1 (q.1 + q.2)).toList) <;> rfl

/-- The locator is right for the frames `fs`. -/
structure LOK (ob : ByteArray) (L : List (Cli.Hash × Nat × Nat)) (fs : List Bytes) : Prop where
  find : ∀ h, (L.find? (·.1 == h)).map (slice ob) = fs.find? (fun b => objHash b = h)
  bound : ∀ x ∈ L, x.2.1 + x.2.2 ≤ ob.size

theorem LOK_base (ob : ByteArray) : LOK ob (objLocs ob) (readFrames ob.toList).1 := by
  refine ⟨fun h => ?_, locsFrom_bound ob 0⟩
  have := locsFrom_find ob 0 (Nat.zero_le _) h
  rw [List.drop_zero] at this
  exact this

theorem slice_append {ob y : ByteArray} {x : Cli.Hash × Nat × Nat} (hx : x.2.1 + x.2.2 ≤ ob.size) :
    slice (ob ++ y) x = slice ob x := by
  unfold slice
  rw [BA.toList_extract, BA.toList_extract, BA.toList_append,
    List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]

theorem find_append_or {α} (p : α → Bool) (l l' : List α) :
    (l ++ l').find? p = (l.find? p).or (l'.find? p) := by
  rw [List.find?_append]

/-- **Appending bytes to a file recovery keeps as it is keeps the locator right**,
with the new frames' locations appended. -/
theorem LOK_extend {ob : ByteArray} {L : List (Cli.Hash × Nat × Nat)} (hv : validB ob = true)
    (hL : LOK ob L (readFrames ob.toList).1) (y : ByteArray) :
    LOK (ob ++ y) (L ++ locsFrom (ob ++ y) ob.size) (readFrames (ob ++ y).toList).1 := by
  have hval := (validB_iff ob).1 hv
  unfold Crash.valid at hval
  have hfr : (readFrames (ob ++ y).toList).1 = (readFrames ob.toList).1 ++ (readFrames y.toList).1 := by
    rw [BA.toList_append]
    conv => lhs; rw [← hval]
    rw [readFrames_append]
  have hdrop : (ob ++ y).toList.drop ob.size = y.toList := by
    rw [BA.toList_append, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
    rfl
  have hsz : ob.size ≤ (ob ++ y).size := by simp
  refine ⟨fun h => ?_, fun x hx => ?_⟩
  · rw [hfr, find_append_or, find_append_or]
    have hn := locsFrom_find (ob ++ y) ob.size hsz h
    rw [hdrop] at hn
    rw [← hL.find h, ← hn]
    cases hf : L.find? (·.1 == h) with
    | none => rfl
    | some x =>
      have hx := hL.bound x (List.mem_of_find?_eq_some hf)
      simp [slice_append hx]
  · rcases List.mem_append.1 hx with hx | hx
    · exact Nat.le_trans (hL.bound x hx) hsz
    · exact locsFrom_bound _ _ x hx

/-! ## The change index -/

theorem find_filterMap_with (ob : ByteArray) (L : List (Cli.Hash × Nat × Nat)) (i : ChangeId) :
    ∀ rs : List (Record Cli.Hash),
      ((ixWith ob L rs).find? (·.1 == i)).bind (fun x => objAt ob x.2.1 x.2.2) =
        (rs.filterMap fun r => match r with
          | .submit h => (L.find? (·.1 == h)).bind fun x => objAt ob x.2.1 x.2.2
          | .land _ => none).find? (·.id == i)
  | [] => rfl
  | r :: rs => by
    have ih := find_filterMap_with ob L i rs
    unfold ixWith at ih ⊢
    cases r with
    | land c => simpa only [List.filterMap_cons] using ih
    | submit h =>
      simp only [List.filterMap_cons]
      cases hl : L.find? (·.1 == h) with
      | none => simpa using ih
      | some x =>
        simp only [Option.bind_some]
        cases ho : objAt ob x.2.1 x.2.2 with
        | none => simpa using ih
        | some o =>
          simp only [Option.map_some, List.find?_cons]
          by_cases e : o.id = i
          · simp [e, ho]
          · have e' : (o.id == i) = false := by simp [e]
            simp only [e', ih]

theorem objAt_slice (ob : ByteArray) (x : Cli.Hash × Nat × Nat) :
    objAt ob x.2.1 x.2.2 = cobjC.decode (slice ob x) := rfl

/-- **Reading through `ixWith` with a right locator is `changesSpec`.** -/
theorem changeAt_with {ob : ByteArray} {L : List (Cli.Hash × Nat × Nat)} {fs : List Bytes}
    (hL : LOK ob L fs) (rs : List (Record Cli.Hash)) (i : ChangeId) :
    changeAt ob (ixWith ob L rs) i = changesSpec fs rs i := by
  unfold changeAt changesSpec
  rw [find_filterMap_with]
  congr 2
  funext r
  cases r with
  | land _ => rfl
  | submit h =>
    simp only
    rw [← hL.find h]
    cases L.find? (·.1 == h) <;> rfl

/-- Every submit of `rs` names an object of `fs`. -/
def Resolved (fs : List Bytes) (rs : List (Record Cli.Hash)) : Prop :=
  ∀ h, Record.submit h ∈ rs → (fs.find? (fun b => objHash b = h)).isSome

theorem ixWith_old {ob y : ByteArray} {L L2 : List (Cli.Hash × Nat × Nat)} {fs : List Bytes}
    (hL : LOK ob L fs) : ∀ rs : List (Record Cli.Hash), Resolved fs rs →
      ixWith (ob ++ y) (L ++ L2) rs = ixWith ob L rs
  | [], _ => rfl
  | r :: rs, hr => by
    have ih := ixWith_old (y := y) (L2 := L2) hL rs (fun h hm => hr h (List.mem_cons_of_mem _ hm))
    unfold ixWith at ih ⊢
    simp only [List.filterMap_cons]
    rw [ih]
    cases r with
    | land c => rfl
    | submit h =>
      have hs := hr h (List.mem_cons_self ..)
      rw [← hL.find h] at hs
      cases hf : L.find? (·.1 == h) with
      | none => rw [hf] at hs; cases hs
      | some x =>
        have hx := hL.bound x (List.mem_of_find?_eq_some hf)
        simp only [find_append_or, hf, Option.some_or, Option.bind_some, objAt_slice, slice_append hx]

/-- **The index of the grown files is the old index, then the new records' entries.** -/
theorem ixWith_extend {ob y : ByteArray} {L L2 : List (Cli.Hash × Nat × Nat)} {fs : List Bytes}
    (hL : LOK ob L fs) {rs : List (Record Cli.Hash)} (hr : Resolved fs rs) (rs2 : List (Record Cli.Hash)) :
    ixWith (ob ++ y) (L ++ L2) (rs ++ rs2) = ixWith ob L rs ++ ixWith (ob ++ y) (L ++ L2) rs2 := by
  have : ixWith (ob ++ y) (L ++ L2) (rs ++ rs2) =
      ixWith (ob ++ y) (L ++ L2) rs ++ ixWith (ob ++ y) (L ++ L2) rs2 := by
    unfold ixWith; rw [List.filterMap_append]
  rw [this, ixWith_old hL rs hr]

/-! ## After a load, every submit is resolved -/

theorem resolved_replay : ∀ (rs : List (Record Cli.Hash)) (st st' : FState),
    rs.foldlM FState.replay st = .ok st' → ∀ h, Record.submit h ∈ rs → (st.objs.getObj cobjC h).isSome
  | [], _, _, _, h, hm => by cases hm
  | r :: rs, st, st', hf, h, hm => by
    simp only [List.foldlM_cons, bind, Except.bind] at hf
    cases hr : FState.replay st r with
    | error e => rw [hr] at hf; cases hf
    | ok t =>
    rw [hr] at hf
    have ho : t.objs = st.objs := by
      cases r with
      | land c =>
        unfold FState.replay at hr
        simp only [bind, Except.bind] at hr
        cases hl : st.land c with
        | none => rw [hl] at hr; cases hr
        | some s =>
          rw [hl] at hr; simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
          exact (land_changes hl).2
      | submit hh =>
        unfold FState.replay at hr
        simp only [bind, Except.bind] at hr
        cases hg : st.objs.getObj cobjC hh with
        | none => rw [hg] at hr; cases hr
        | some o =>
          rw [hg] at hr; simp only at hr
          cases hs : st.submit o with
          | none => rw [hs] at hr; cases hr
          | some s =>
            rw [hs] at hr; simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
            exact (submit_changes hs).2.2
    rcases List.mem_cons.1 hm with he | hm
    · subst he
      unfold FState.replay at hr
      simp only [bind, Except.bind] at hr
      cases hg : st.objs.getObj cobjC h with
      | none => rw [hg] at hr; cases hr
      | some o => rfl
    · rw [← ho]; exact resolved_replay rs t st' hf h hm

/-- **After a successful load, every submit names a stored object.** -/
theorem resolved_load {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) :
    Resolved (readFrames o).1 ((readRecords Codec.bytes l).1.getD []) := by
  unfold FState.load at h
  rcases hf : readFrames o with ⟨fs, otail⟩
  rcases hrr : readRecords Codec.bytes l with ⟨rs?, ok⟩
  simp only [hf, hrr] at h
  cases ht : otail.isEmpty <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases ho : fs.foldlM (fun s b => (FObjs.put b s).map (·.2)) {} with
  | none => simp [ho] at h
  | some os =>
  simp only [ho] at h
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases hrs : rs? with
  | none => simp [hrs] at h
  | some rs =>
  simp only [hrs] at h
  intro hh hm
  have := resolved_replay rs _ st h hh hm
  simp only at this
  rw [getObj_table ho hh] at this
  simp only [Option.getD_some]
  cases e : fs.find? (fun b => objHash b = hh) with
  | none => rw [e] at this; cases this
  | some _ => rfl

/-! ## One landing -/

/-- **After a landing, reading through the extended index is the grown store's
loaded state.** The landing appended `y` to the objects (any bytes) and its
records `rs2` to the log; the locator grows by the new frames' locations and
the index by the new records' entries. -/
theorem ix_step {ob y lb lb' : ByteArray} {st st' : FState} {L : List (Cli.Hash × Nat × Nat)}
    (hv : validB ob = true) (hL : LOK ob L (readFrames ob.toList).1)
    (hst : FState.loadB ob lb = .ok st) (rs2 : List (Record Cli.Hash))
    (hrs : (readRecords Codec.bytes lb'.toList).1.getD [] =
      (readRecords Codec.bytes lb.toList).1.getD [] ++ rs2)
    (hst' : FState.loadB (ob ++ y) lb' = .ok st') (i : ChangeId) :
    let L' := L ++ locsFrom (ob ++ y) ob.size
    changeAt (ob ++ y) (ixWith ob L ((readRecords Codec.bytes lb.toList).1.getD []) ++
      ixWith (ob ++ y) L' rs2) i = st'.changes[i]? := by
  intro L'
  rw [loadB_eq] at hst hst'
  have hL' := LOK_extend hv hL y
  rw [← ixWith_extend hL (resolved_load hst) rs2, ← hrs, changeAt_with hL', changes_load hst']

/-! ## The files -/

/-- A locator entry, as stored. -/
def locC : Codec (Cli.Hash × Nat × Nat) := Codec.prod Codec.bytes (Codec.prod Codec.nat Codec.nat)

/-- An index entry, as stored. -/
def ixC : Codec (ChangeId × Nat × Nat) := Codec.prod Codec.nat (Codec.prod Codec.nat Codec.nat)

/-- A file of entries: one frame each. -/
def encEntries {α} (c : Codec α) (l : List α) : Bytes := frames (l.map c.enc)

def readEntries {α} (c : Codec α) (b : Bytes) : Option (List α) := (readLog b).mapM c.decode

theorem readEntries_enc {α} (c : Codec α) (l : List α) : readEntries c (encEntries c l) = some l := by
  unfold readEntries encEntries
  rw [readLog_frames, mapM_decode]

theorem encEntries_append {α} (c : Codec α) (l l' : List α) :
    encEntries c (l ++ l') = encEntries c l ++ encEntries c l' := by
  unfold encEntries frames
  rw [List.map_append, List.flatMap_append]

/-- **The locator file reads back what was written; a landing appends to it.** -/
theorem readLocs_enc (L L2 : List (Cli.Hash × Nat × Nat)) :
    readEntries locC (encEntries locC L ++ encEntries locC L2) = some (L ++ L2) := by
  rw [← encEntries_append, readEntries_enc]

/-- **The index file reads back what was written; a landing appends to it.** -/
theorem readIx_enc (ix ix2 : List (ChangeId × Nat × Nat)) :
    readEntries ixC (encEntries ixC ix ++ encEntries ixC ix2) = some (ix ++ ix2) := by
  rw [← encEntries_append, readEntries_enc]

end Mochi.Disk
