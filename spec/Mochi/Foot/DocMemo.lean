import Mochi.Foot.RequestHeads

namespace Mochi.Foot.DocMemo
open Mochi.Impl Mochi.Impl.Fast Mochi.Forge

@[noinline] def lookup (src : Repo.Src) (cache : Std.HashMap Nat (Thunk (Option Lines.Doc)))
    (f : Nat) : Option Lines.Doc :=
  match cache[f]? with
  | none => src.doc f
  | some t => t.get

/-- Per-reply flattening results; a bundle asks for each document several times. -/
@[noinline] def source (src : Repo.Src) : Repo.Src :=
  let files := ((Repo.files src).getD []).map (·.1)
  let cache := KeyEnv.buildMap (fun f => some (Thunk.mk fun _ => src.doc f)) files
  {src with doc := lookup src cache}

theorem source_eq (src : Repo.Src) : source src = src := by
  let files := ((Repo.files src).getD []).map (·.1)
  let get := fun f => some (Thunk.mk fun _ => src.doc f)
  let cache := KeyEnv.buildMap get files
  have he : lookup src cache = src.doc := by
    funext f
    have h := KeyEnv.buildMap_inv get files {} (fun _ => .inl (by simp)) f
    change cache[f]? = none ∨ cache[f]? = get f at h
    unfold lookup
    rcases h with h | h
    · rw [h]
    · rw [h]
      rfl
  change {src with doc := lookup src cache} = src
  rw [he]

end Mochi.Foot.DocMemo
