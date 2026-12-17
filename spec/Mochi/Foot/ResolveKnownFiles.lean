import Mochi.Foot.ResolveKnown
import Mochi.Foot.ResolveIndexed

/-! Validation can use a direct file-item or landing-item witness. Unknown
IDs retain the original first-error order and complete context fallback. -/
namespace Mochi.Foot.ResolveKnownFiles
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

theorem indexed_eq (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) (ids : List String) :
    ResolveIndexed.items cache ids R rows =
      .ok ((ResolveStaleItems.all cache R (namedRows ids rows)).filter fun it => ids.contains it.id) := by
  unfold ResolveIndexed.items
  split
  · next h =>
    rw [ResolveStaleItems.items_eq cache R rows ids h, ← ResolveStaleItems.all_eq]
    rfl
  · change (ConflictsDrops.items cache R (namedRows ids rows)).map _ = _
    rw [← ResolveStaleItems.all_eq]
    rfl

theorem file_mem (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (f : Nat) (p : List String) (hf : (f,p) ∈ ConflictsBound.conflictFiles R) :
    fileItem f p ∈ ResolveStaleItems.all cache R rows := by
  unfold ResolveStaleItems.all
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨(f,p),hf,rfl⟩)))

theorem landing_mem (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (i : Nat) (fs : List Flag) (hr : (i,fs) ∈ rows) (ho : (R.obj i).isSome = true) :
    ∃ it ∈ ResolveStaleItems.all cache R rows, it.id = s!"L{i}" := by
  let src := ReplyRd.src R []
  let L := ConflictsMeta.labelsKeys cache R
  let fo := Repo.files src
  let cf := ConflictsBound.conflictFiles R
  let dr := ConflictsDrops.dropped cache R
  let tc := treeConflicts src.tree
  let es := ConflictsMeta.edgesKeys cache R
  let adj := adjOf es
  let SW := ConflictsMeta.writesKeys cache R
  let SR := ConflictReadPaths.reads R src fo
  let land := fun (x : Nat × List Flag) => ConflictsMeta.landing R L SW SR src fo cf dr tc es adj
    (L.length+1) R.main.toList x.1 x.2
  have hs : (land (i,fs)).isSome = true := by
    cases hc : R.obj i with
    | none => simp only [hc,Option.isSome_none,Bool.false_eq_true] at ho
    | some o => simp only [land,ConflictsMeta.landing,ConflictsMeta.lookup,hc,Option.map_some,
        bind,Option.bind,Option.pure_def,Option.isSome_some]
  cases he : land (i,fs) with
  | none => simp only [he,Option.isSome_none,Bool.false_eq_true] at hs
  | some it =>
    refine ⟨it,?_,?_⟩
    · have hm : it ∈ rows.filterMap land := List.mem_filterMap.mpr ⟨(i,fs),hr,he⟩
      unfold ResolveStaleItems.all
      exact List.mem_append_right _ hm
    · apply ResolveStaleItems.landing_id
      exact he

def known (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) (ids : List String) : Bool :=
  let cf := Thunk.mk fun _ => ConflictsBound.conflictFiles R
  ids.all fun id => ResolveKnown.known cache R rows [id] ||
    (id.startsWith "F" && cf.get.any fun x => s!"F{x.1}" == id)

theorem known_sound (cache : KeyCache) (R : Rd) (hc : cache.Valid R)
    (rows : List (ChangeId × List Flag)) (ids : List String) (hk : known cache R rows ids = true)
    (id : String) (hid : id ∈ ids) :
    ∃ it ∈ ResolveStaleItems.all cache R (namedRows ids rows), it.id = id := by
  unfold known at hk
  have hi := List.all_eq_true.mp hk id hid
  simp only [Bool.or_eq_true] at hi
  rcases hi with hl | hf
  · have hh : rows.any (fun (i,_) => s!"L{i}" == id && (readKeysCache R.obj cache i).isSome) = true := by
      simpa only [ResolveKnown.known,List.all_cons,List.all_nil,Bool.and_true] using hl
    simp only [List.any_eq_true,Bool.and_eq_true] at hh
    obtain ⟨⟨i,fs⟩,hr,hi,ho⟩ := hh
    have heid : s!"L{i}" = id := eq_of_beq hi
    have hn : (i,fs) ∈ namedRows ids rows := by
      exact List.mem_filter.mpr ⟨hr,by simpa only [heid] using List.contains_iff_mem.mpr hid⟩
    have ho' : (R.obj i).isSome = true := by
      simpa only [KeyCache.read_eq cache R hc,Option.isSome_map] using ho
    obtain ⟨it,hm,hiid⟩ := landing_mem cache R (namedRows ids rows) i fs hn ho'
    exact ⟨it,hm,hiid.trans heid⟩
  · simp only [Bool.and_eq_true] at hf
    have ha := hf.2
    obtain ⟨⟨f,p⟩,hm,he⟩ := List.any_eq_true.mp ha
    refine ⟨fileItem f p,file_mem cache R (namedRows ids rows) f p hm,?_⟩
    exact eq_of_beq he

def validate {α : Type} (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (ids : List String) (fail : String → α) (next : Unit → α) : α :=
  if known cache R rows ids then next () else
    ResolveContext.validate ids (ResolveIndexed.items cache ids R rows) fail next

theorem validate_eq {α : Type} (cache : KeyCache) (R : Rd) (hc : cache.Valid R)
    (rows : List (ChangeId × List Flag)) (ids : List String) (fail : String → α) (next : Unit → α) :
    validate cache R rows ids fail next =
      ResolveContext.validate ids (ResolveIndexed.items cache ids R rows) fail next := by
  unfold validate
  split
  · next hk =>
    have hz : ids.find? (fun id => !(ResolveStaleItems.all cache R (namedRows ids rows)).any (·.id == id)) = none := by
      apply List.find?_eq_none.mpr
      intro id hid
      obtain ⟨it,hm,hi⟩ := known_sound cache R hc rows ids hk id hid
      have ha : (ResolveStaleItems.all cache R (namedRows ids rows)).any (·.id == id) = true :=
        List.any_eq_true.mpr ⟨it,hm,by simp only [hi,beq_self_eq_true]⟩
      simp [ha]
    simp only [indexed_eq,ResolveContext.validate,ResolveContext.find_unknown_filter,hz]
  · rfl

#print axioms indexed_eq
#print axioms file_mem
#print axioms landing_mem
#print axioms known_sound
#print axioms validate_eq
end Mochi.Foot.ResolveKnownFiles
