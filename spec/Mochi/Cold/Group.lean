/-!
# Grouping history by file, exactly undone (C28)

Compressing history works better when each file's history sits together, inside
DEFLATE's 32 KB window (`docs/history-compression.md`: 13% smaller on Cove). But the
store's order is the order of changes. Here records `(key, payload)` (key: the file;
payload: a line text) are split into the key sequence and one bucket per key, and
`ungroup` rebuilds the original list from the two, exactly (`ungroup_group`).

The key sequence costs little: in Mochi it is the order of a change's line insertions,
which the change itself records. Brute-forced first
(`tools/cold_group_check.py`, every list of up to 6 records over 3 keys).
-/

namespace Mochi.Cold

variable {κ α : Type} [DecidableEq κ]

/-- Each key of `K`, with the payloads of `s` under that key, in order. -/
def buckets (K : List κ) (s : List (κ × α)) : List (κ × List α) :=
  K.map fun k => (k, (s.filter (·.1 == k)).map (·.2))

/-- Take the first payload of key `k`'s bucket (the first bucket with key `k`). -/
def pop (k : κ) : List (κ × List α) → Option (α × List (κ × List α))
  | [] => none
  | (k', l) :: r =>
    if k = k' then
      match l with
      | [] => none
      | a :: l' => some (a, (k', l') :: r)
    else (pop k r).map fun (a, r') => (a, (k', l) :: r')

/-- Rebuild records from the key sequence and the buckets. -/
def ungroup : List κ → List (κ × List α) → Option (List (κ × α))
  | [], _ => some []
  | k :: ks, b => do
    let (a, b') ← pop k b
    let rest ← ungroup ks b'
    pure ((k, a) :: rest)

/-- The keys of `s` in first-seen order, each once. -/
def keysOf : List (κ × α) → List κ
  | [] => []
  | (k, _) :: s => k :: (keysOf s).filter (· ≠ k)

/-- The payloads of `s` under key `k`, in order. -/
def bucket (k : κ) (s : List (κ × α)) : List α := (s.filter (·.1 == k)).map (·.2)

theorem buckets_cons (k : κ) (K : List κ) (s : List (κ × α)) :
    buckets (k :: K) s = (k, bucket k s) :: buckets K s := rfl

theorem bucket_self (k : κ) (a : α) (s : List (κ × α)) :
    bucket k ((k, a) :: s) = a :: bucket k s := by
  simp [bucket]

theorem bucket_other {k k' : κ} (a : α) (s : List (κ × α)) (h : k ≠ k') :
    bucket k' ((k, a) :: s) = bucket k' s := by
  simp [bucket, h]

theorem buckets_cons_other {K : List κ} {k : κ} {a : α} {s : List (κ × α)} (h : k ∉ K) :
    buckets K ((k, a) :: s) = buckets K s := by
  induction K with
  | nil => rfl
  | cons k' K ih =>
    have hne : k ≠ k' := fun e => h (e ▸ List.mem_cons_self ..)
    rw [buckets_cons, buckets_cons, bucket_other a s hne, ih (fun hm => h (List.mem_cons_of_mem _ hm))]

theorem pop_buckets {K : List κ} (hK : K.Nodup) {k : κ} (hk : k ∈ K) (a : α) (s : List (κ × α)) :
    pop k (buckets K ((k, a) :: s)) = some (a, buckets K s) := by
  induction K with
  | nil => cases hk
  | cons k' K ih =>
    have hnd := List.nodup_cons.mp hK
    by_cases e : k = k'
    · subst e
      rw [buckets_cons, bucket_self, buckets_cons_other hnd.1, buckets_cons]
      simp [pop]
    · have hk' : k ∈ K := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h e
        · exact h
      rw [buckets_cons, buckets_cons, bucket_other a s e]
      simp only [pop, e, ↓reduceIte, ih hnd.2 hk', Option.map_some]

/-- **Grouping is exactly undone**: for any key list `K` without repeats that covers the
keys of `s`, the key sequence and the buckets give back `s`. -/
theorem ungroup_buckets {K : List κ} (hK : K.Nodup) :
    ∀ s : List (κ × α), (∀ x ∈ s, x.1 ∈ K) → ungroup (s.map (·.1)) (buckets K s) = some s
  | [], _ => rfl
  | (k, a) :: s, hs => by
    have hk : k ∈ K := hs (k, a) (List.mem_cons_self ..)
    have ih := ungroup_buckets hK s fun x hx => hs x (List.mem_cons_of_mem _ hx)
    simp [ungroup, pop_buckets hK hk, ih]

theorem mem_keysOf : ∀ {s : List (κ × α)} {k : κ}, k ∈ keysOf s ↔ ∃ a, (k, a) ∈ s
  | [], _ => by simp [keysOf]
  | (k', a') :: s, k => by
    by_cases e : k = k'
    · subst e; simp [keysOf]
    · simp [keysOf, e, mem_keysOf]

theorem nodup_keysOf : ∀ s : List (κ × α), (keysOf s).Nodup
  | [] => List.nodup_nil
  | (k, _) :: s => by
    simp only [keysOf]
    exact List.nodup_cons.mpr ⟨by simp, (nodup_keysOf s).filter _⟩

/-- With the keys in first-seen order (`keysOf`): `ungroup` undoes `group`. -/
def group (s : List (κ × α)) : List κ × List (κ × List α) := (s.map (·.1), buckets (keysOf s) s)

theorem ungroup_group (s : List (κ × α)) : ungroup (group s).1 (group s).2 = some s :=
  ungroup_buckets (nodup_keysOf s) s fun x hx => mem_keysOf.mpr ⟨x.2, hx⟩

end Mochi.Cold
