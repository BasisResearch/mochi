/-!
# JSON values: encoding and a parser that inverts it

The forge's wire format. `J` is a JSON value (numbers are naturals: every
number the forge prints is a count or an id). `J.enc` prints it with no
whitespace; strings escape `"`, `\` and the control characters (`\u00XX`),
everything else verbatim, so the output is standard JSON (RFC 8259) any
client can read. `parse` reads exactly this form back.

`parse_enc`: `parse (J.enc j) = some j`. The encoding is injective and
self-delimiting, so what a client receives determines the answer.
-/

namespace Mochi.Forge.Json

inductive J where
  | null
  | bool (b : Bool)
  | num (n : Nat)
  | str (s : String)
  | arr (xs : List J)
  | obj (kvs : List (String × J))
  deriving Repr, Inhabited

/-! ## Encoding -/

def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

def hexDigit (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Decimal digits, most significant first. -/
def decimal (n : Nat) : List Char :=
  if _ : n < 10 then [digitChar n] else decimal (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

def escC (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c.toNat < 32 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

def encStr (s : List Char) : List Char := '"' :: s.flatMap escC ++ ['"']

mutual
def J.enc : J → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => decimal n
  | .str s => encStr s.toList
  | .arr [] => ['[', ']']
  | .arr (x :: xs) => '[' :: J.enc x ++ encTail xs ++ [']']
  | .obj [] => ['{', '}']
  | .obj ((k, v) :: kvs) => '{' :: encStr k.toList ++ ':' :: J.enc v ++ encObjTail kvs ++ ['}']

def encTail : List J → List Char
  | [] => []
  | x :: xs => ',' :: J.enc x ++ encTail xs

def encObjTail : List (String × J) → List Char
  | [] => []
  | (k, v) :: kvs => ',' :: encStr k.toList ++ ':' :: J.enc v ++ encObjTail kvs
end

/-! ### Encoding without deep recursion

`J.enc` recurses once per array element (`encTail`), so a large answer needs
a stack as deep as its longest array: more than a browser gives. `encAcc`
appends to an accumulator and walks each array in a loop (a tail call), so
its depth is only the nesting depth. `enc_eq_encFast`: it is `J.enc`, and the
compiler uses it in `J.enc`'s place (`@[csimp]`). -/

mutual
def encAcc : J → Array Char → Array Char
  | .null, a => a ++ #['n', 'u', 'l', 'l']
  | .bool true, a => a ++ #['t', 'r', 'u', 'e']
  | .bool false, a => a ++ #['f', 'a', 'l', 's', 'e']
  | .num n, a => a ++ (decimal n).toArray
  | .str s, a => a ++ (encStr s.toList).toArray
  | .arr [], a => a ++ #['[', ']']
  | .arr (x :: xs), a => (encTailAcc xs (encAcc x (a.push '['))).push ']'
  | .obj [], a => a ++ #['{', '}']
  | .obj ((k, v) :: kvs), a =>
    (encObjTailAcc kvs (encAcc v (((a.push '{') ++ (encStr k.toList).toArray).push ':'))).push '}'

def encTailAcc : List J → Array Char → Array Char
  | [], a => a
  | x :: xs, a => encTailAcc xs (encAcc x (a.push ','))

def encObjTailAcc : List (String × J) → Array Char → Array Char
  | [], a => a
  | (k, v) :: kvs, a => encObjTailAcc kvs (encAcc v (((a.push ',') ++ (encStr k.toList).toArray).push ':'))
end

mutual
theorem encAcc_eq : ∀ (j : J) (a : Array Char), (encAcc j a).toList = a.toList ++ j.enc
  | .null, a => by simp [encAcc, J.enc]
  | .bool true, a => by simp [encAcc, J.enc]
  | .bool false, a => by simp [encAcc, J.enc]
  | .num n, a => by simp [encAcc, J.enc]
  | .str s, a => by simp [encAcc, J.enc]
  | .arr [], a => by simp [encAcc, J.enc]
  | .arr (x :: xs), a => by
    simp [encAcc, J.enc, encTailAcc_eq xs, encAcc_eq x]
  | .obj [], a => by simp [encAcc, J.enc]
  | .obj ((k, v) :: kvs), a => by
    simp [encAcc, J.enc, encObjTailAcc_eq kvs, encAcc_eq v]

theorem encTailAcc_eq : ∀ (xs : List J) (a : Array Char), (encTailAcc xs a).toList = a.toList ++ encTail xs
  | [], a => by simp [encTailAcc, encTail]
  | x :: xs, a => by simp [encTailAcc, encTail, encTailAcc_eq xs, encAcc_eq x]

theorem encObjTailAcc_eq : ∀ (kvs : List (String × J)) (a : Array Char),
    (encObjTailAcc kvs a).toList = a.toList ++ encObjTail kvs
  | [], a => by simp [encObjTailAcc, encObjTail]
  | (k, v) :: kvs, a => by simp [encObjTailAcc, encObjTail, encObjTailAcc_eq kvs, encAcc_eq v]
end

def J.encFast (j : J) : List Char := (encAcc j #[]).toList

@[csimp] theorem enc_eq_encFast : @J.enc = @J.encFast := by
  funext j; simp [J.encFast, encAcc_eq]

/-! ### Encoding straight into a `String`

`encS j s` appends `J.enc j` to `s` (`encS_eq`), without building the
answer as a list of characters first: for a 20 MB answer that list is most
of the memory a request uses. Arrays are walked in a loop, as `encAcc`. -/

/-- `s` followed by the escaped characters of `cs` (`escS_eq`). -/
def escS : String → List Char → String
  | s, [] => s
  | s, c :: cs => escS (s ++ String.ofList (escC c)) cs

theorem escS_eq : ∀ (s : String) (cs : List Char), escS s cs = s ++ String.ofList (cs.flatMap escC)
  | s, [] => by simp [escS]
  | s, c :: cs => by
    rw [escS, escS_eq _ cs, List.flatMap_cons, String.ofList_append, String.append_assoc]

def strS (s : String) (k : String) : String := (escS (s.push '"') k.toList).push '"'

theorem push_eq (s : String) (c : Char) : s.push c = s ++ String.ofList [c] :=
  (String.append_left_inj s).mp rfl

theorem strS_eq (s k : String) : strS s k = s ++ String.ofList (encStr k.toList) := by
  simp only [strS, encStr, push_eq, escS_eq, String.append_assoc, ← String.ofList_append,
    List.cons_append, List.nil_append]

mutual
def encS : J → String → String
  | .null, s => s ++ "null"
  | .bool true, s => s ++ "true"
  | .bool false, s => s ++ "false"
  | .num n, s => s ++ String.ofList (decimal n)
  | .str k, s => strS s k
  | .arr [], s => s ++ "[]"
  | .arr (x :: xs), s => (encTailS xs (encS x (s.push '['))).push ']'
  | .obj [], s => s ++ "{}"
  | .obj ((k, v) :: kvs), s => (encObjTailS kvs (encS v ((strS (s.push '{') k).push ':'))).push '}'

def encTailS : List J → String → String
  | [], s => s
  | x :: xs, s => encTailS xs (encS x (s.push ','))

def encObjTailS : List (String × J) → String → String
  | [], s => s
  | (k, v) :: kvs, s => encObjTailS kvs (encS v ((strS (s.push ',') k).push ':'))
end

mutual
theorem encS_eq : ∀ (j : J) (s : String), encS j s = s ++ String.ofList j.enc
  | .null, s => by simp only [encS, J.enc]
  | .bool true, s => by simp only [encS, J.enc]
  | .bool false, s => by simp only [encS, J.enc]
  | .num n, s => by simp only [encS, J.enc]
  | .str k, s => by simp only [encS, J.enc, strS_eq]
  | .arr [], s => by simp only [encS, J.enc]
  | .arr (x :: xs), s => by
    simp only [encS, J.enc, push_eq, encTailS_eq xs, encS_eq x, String.append_assoc,
      ← String.ofList_append, List.cons_append, List.nil_append, List.append_assoc]
  | .obj [], s => by simp only [encS, J.enc]
  | .obj ((k, v) :: kvs), s => by
    simp only [encS, J.enc, push_eq, strS_eq, encObjTailS_eq kvs, encS_eq v, String.append_assoc,
      ← String.ofList_append, List.cons_append, List.nil_append, List.append_assoc]

theorem encTailS_eq : ∀ (xs : List J) (s : String), encTailS xs s = s ++ String.ofList (encTail xs)
  | [], s => by simp [encTailS, encTail]
  | x :: xs, s => by
    simp only [encTailS, encTail, push_eq, encTailS_eq xs, encS_eq x, String.append_assoc,
      ← String.ofList_append, List.cons_append, List.nil_append]

theorem encObjTailS_eq : ∀ (kvs : List (String × J)) (s : String),
    encObjTailS kvs s = s ++ String.ofList (encObjTail kvs)
  | [], s => by simp [encObjTailS, encObjTail]
  | (k, v) :: kvs, s => by
    simp only [encObjTailS, encObjTail, push_eq, strS_eq, encObjTailS_eq kvs, encS_eq v,
      String.append_assoc, ← String.ofList_append, List.cons_append, List.nil_append, List.append_assoc]
end

/-! ## Parsing -/

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

/-- The characters of a string body up to its closing quote, unescaped. -/
def parseStr : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: r => some ([], r)
  | '\\' :: '"' :: r => (parseStr r).map fun (s, r) => ('"' :: s, r)
  | '\\' :: '\\' :: r => (parseStr r).map fun (s, r) => ('\\' :: s, r)
  | '\\' :: 'u' :: '0' :: '0' :: a :: b :: r =>
    match hexVal a, hexVal b with
    | some x, some y => (parseStr r).map fun (s, r) => (Char.ofNat (16 * x + y) :: s, r)
    | _, _ => none
  | '\\' :: _ => none
  | c :: r => (parseStr r).map fun (s, r) => (c :: s, r)

def digitsVal (ds : List Char) : Nat := ds.foldl (fun a c => 10 * a + (c.toNat - 48)) 0

def parseNum (cs : List Char) : Option (J × List Char) :=
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then none else some (.num (digitsVal ds), cs.dropWhile Char.isDigit)

mutual
/-- One value; `fuel` bounds the nesting and list lengths. -/
def parseV : Nat → List Char → Option (J × List Char)
  | 0, _ => none
  | _ + 1, 'n' :: 'u' :: 'l' :: 'l' :: r => some (.null, r)
  | _ + 1, 't' :: 'r' :: 'u' :: 'e' :: r => some (.bool true, r)
  | _ + 1, 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (.bool false, r)
  | _ + 1, '"' :: r => (parseStr r).map fun (s, r) => (.str (String.ofList s), r)
  | _ + 1, '[' :: ']' :: r => some (.arr [], r)
  | n + 1, '[' :: r => (parseItems n r).map fun (xs, r) => (.arr xs, r)
  | _ + 1, '{' :: '}' :: r => some (.obj [], r)
  | n + 1, '{' :: r => (parseFields n r).map fun (kvs, r) => (.obj kvs, r)
  | _ + 1, cs => parseNum cs

/-- `v (, v)* ]` -/
def parseItems : Nat → List Char → Option (List J × List Char)
  | 0, _ => none
  | n + 1, cs => match parseV n cs with
    | some (v, ',' :: r) => (parseItems n r).map fun (vs, r) => (v :: vs, r)
    | some (v, ']' :: r) => some ([v], r)
    | _ => none

/-- `"k":v (, "k":v)* }` -/
def parseFields : Nat → List Char → Option (List (String × J) × List Char)
  | 0, _ => none
  | n + 1, '"' :: cs => match parseStr cs with
    | some (k, ':' :: r) => match parseV n r with
      | some (v, ',' :: r) => (parseFields n r).map fun (kvs, r) => ((String.ofList k, v) :: kvs, r)
      | some (v, '}' :: r) => some ([(String.ofList k, v)], r)
      | _ => none
    | _ => none
  | _ + 1, _ => none
end

/-- A whole document: one value and nothing after it. -/
def parse (cs : List Char) : Option J :=
  match parseV (cs.length + 1) cs with
  | some (j, []) => some j
  | _ => none

/-! ## Round trip -/

mutual
/-- Fuel a value needs: one per list or object level and element. -/
def J.size : J → Nat
  | .arr xs => 1 + sizeL xs
  | .obj kvs => 1 + sizeF kvs
  | _ => 0

def sizeL : List J → Nat
  | [] => 0
  | x :: xs => J.size x + 1 + sizeL xs

def sizeF : List (String × J) → Nat
  | [] => 0
  | (_, v) :: kvs => J.size v + 1 + sizeF kvs
end

/-- The encoding of a value never ends inside a number when followed by any
of the characters the encoder puts after a value. -/
def Delim (r : List Char) : Prop := ∀ c, r.head? = some c → c.isDigit = false

theorem digitChar_spec : ∀ k, k < 10 → (digitChar k).toNat = 48 + k ∧ (digitChar k).isDigit = true := by decide
theorem hex_spec : ∀ d, d < 16 → hexVal (hexDigit d) = some d := by decide

theorem decimal_eq (n : Nat) : decimal n = if n < 10 then [digitChar n] else decimal (n / 10) ++ [digitChar (n % 10)] := by
  rw [decimal]; split <;> simp_all

theorem decimal_digits (n : Nat) : ∀ c ∈ decimal n, c.isDigit = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [decimal_eq]
    split
    · rename_i h; intro c hc; simp at hc; subst hc; exact (digitChar_spec n h).2
    · rename_i h; intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact ih (n / 10) (by omega) c hc
      · simp at hc; subst hc; exact (digitChar_spec _ (Nat.mod_lt _ (by omega))).2

theorem digitsVal_decimal (n : Nat) : digitsVal (decimal n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [decimal_eq]
    split
    · rename_i h; simp [digitsVal, (digitChar_spec n h).1]
    · rename_i h
      have ih' := ih (n / 10) (by omega)
      unfold digitsVal at ih' ⊢
      rw [List.foldl_append, ih']
      simp [(digitChar_spec _ (Nat.mod_lt n (by omega))).1]
      omega

theorem decimal_ne_nil (n : Nat) : decimal n ≠ [] := by
  rw [decimal_eq]; split <;> simp

theorem parseNum_decimal (n : Nat) (r : List Char) (hr : Delim r) :
    parseNum (decimal n ++ r) = some (.num n, r) := by
  have hd := decimal_digits n
  have ht : (decimal n ++ r).takeWhile Char.isDigit = decimal n := by
    rw [List.takeWhile_append_of_pos hd]
    cases r with
    | nil => simp
    | cons c r => rw [List.takeWhile_cons_of_neg (by simp [hr c rfl])]; simp
  have hdw : (decimal n ++ r).dropWhile Char.isDigit = r := by
    rw [List.dropWhile_append_of_pos hd]
    cases r with
    | nil => simp
    | cons c r => exact List.dropWhile_cons_of_neg (by simp [hr c rfl])
  unfold parseNum
  simp only [ht, hdw, digitsVal_decimal]
  have := decimal_ne_nil n
  cases h : decimal n with
  | nil => exact absurd h this
  | cons _ _ => simp
theorem parseStr_esc (s r : List Char) : parseStr (s.flatMap escC ++ '"' :: r) = some (s, r) := by
  induction s with
  | nil => simp [parseStr]
  | cons c s ih =>
    rw [List.flatMap_cons, List.append_assoc]
    by_cases h1 : c = '"'
    · subst h1; simp [escC, parseStr, ih]
    by_cases h2 : c = '\\'
    · subst h2; simp [escC, parseStr, ih]
    by_cases h3 : c.toNat < 32
    · have he : escC c = ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] := by
        simp [escC, h1, h2, h3]
      rw [he]
      simp only [List.cons_append, List.nil_append]
      rw [parseStr]
      simp only [hex_spec _ (by omega : c.toNat / 16 < 16), hex_spec _ (Nat.mod_lt _ (by omega)), ih,
        Option.map_some]
      have : 16 * (c.toNat / 16) + c.toNat % 16 = c.toNat := by omega
      rw [this, Char.ofNat_toNat]
    · have he : escC c = [c] := by simp [escC, h1, h2, h3]
      rw [he]
      simp only [List.cons_append, List.nil_append]
      rw [parseStr]
      · simp [ih]
      all_goals simp_all

theorem parseV_digit {n : Nat} {c : Char} {cs : List Char} (h : c.isDigit = true) :
    parseV (n + 1) (c :: cs) = parseNum (c :: cs) := by
  unfold parseV
  split <;> simp_all <;> contradiction

theorem enc_head (j : J) : ∃ c cs, J.enc j = c :: cs ∧ c ≠ ']' ∧ c ≠ '}' := by
  cases j with
  | null => exact ⟨_, _, rfl, by decide, by decide⟩
  | bool b => cases b <;> exact ⟨_, _, rfl, by decide, by decide⟩
  | num n =>
    have hd := decimal_digits n
    cases h : decimal n with
    | nil => exact absurd h (decimal_ne_nil n)
    | cons c cs =>
      have hc := hd c (by rw [h]; exact List.mem_cons_self ..)
      refine ⟨c, cs, by simp [J.enc, h], ?_, ?_⟩ <;> (rintro rfl; revert hc; decide)
  | str s => exact ⟨'"', _, rfl, by decide, by decide⟩
  | arr xs => cases xs <;> exact ⟨'[', _, rfl, by decide, by decide⟩
  | obj kvs => cases kvs with
    | nil => exact ⟨_, _, rfl, by decide, by decide⟩
    | cons kv kvs => obtain ⟨k, v⟩ := kv; exact ⟨'{', _, rfl, by decide, by decide⟩

theorem delim_cons {c : Char} {r : List Char} (h : c.isDigit = false) : Delim (c :: r) := by
  intro d hd; simp at hd; subst hd; exact h

theorem delim_tail (xs : List J) (r : List Char) : Delim (encTail xs ++ ']' :: r) := by
  cases xs <;> simp [encTail] <;> exact delim_cons (by decide)

theorem delim_objTail (kvs : List (String × J)) (r : List Char) : Delim (encObjTail kvs ++ '}' :: r) := by
  cases kvs with
  | nil => exact delim_cons (by decide)
  | cons kv kvs => obtain ⟨k, v⟩ := kv; simp only [encObjTail, List.cons_append]; exact delim_cons (by decide)

theorem parse_all : ∀ n : Nat,
    (∀ (j : J) (r : List Char), j.size < n → Delim r → parseV n (j.enc ++ r) = some (j, r)) ∧
    (∀ (x : J) (xs : List J) (r : List Char), sizeL (x :: xs) < n →
      parseItems n (x.enc ++ encTail xs ++ ']' :: r) = some (x :: xs, r)) ∧
    (∀ (k : String) (v : J) (kvs : List (String × J)) (r : List Char), sizeF ((k, v) :: kvs) < n →
      parseFields n (encStr k.toList ++ ':' :: v.enc ++ encObjTail kvs ++ '}' :: r) =
        some ((k, v) :: kvs, r))
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihV, ihI, ihF⟩ := parse_all n
    refine ⟨fun j r hs hr => ?_, fun x xs r hs => ?_, fun k v kvs r hs => ?_⟩
    · cases j with
      | null => simp [J.enc, parseV]
      | bool b => cases b <;> simp [J.enc, parseV]
      | num m =>
        simp only [J.enc]
        have hd := decimal_digits m
        cases h : decimal m with
        | nil => exact absurd h (decimal_ne_nil m)
        | cons c cs =>
          rw [List.cons_append, parseV_digit (hd c (by rw [h]; exact List.mem_cons_self ..)),
            ← List.cons_append, ← h, parseNum_decimal m r hr]
      | str s =>
        simp only [J.enc, encStr, List.cons_append, List.append_assoc, List.nil_append]
        rw [parseV]
        · simp [parseStr_esc]
      | arr xs =>
        cases xs with
        | nil => simp [J.enc, parseV]
        | cons x xs =>
          simp only [J.size, sizeL] at hs
          obtain ⟨c, cs, hc, hc1, -⟩ := enc_head x
          have hi := ihI x xs r (by simp only [sizeL]; omega)
          simp only [J.enc, List.cons_append, List.append_assoc, List.nil_append] at hi ⊢
          rw [hc] at hi ⊢
          simp only [List.cons_append] at hi ⊢
          rw [parseV]
          · simp [hi]
          all_goals simp_all
      | obj kvs =>
        cases kvs with
        | nil => simp [J.enc, parseV]
        | cons kv kvs =>
          obtain ⟨k, v⟩ := kv
          simp only [J.size, sizeF] at hs
          have hf := ihF k v kvs r (by simp only [sizeF]; omega)
          simp only [J.enc, encStr, List.cons_append, List.append_assoc, List.nil_append] at hf ⊢
          rw [parseV]
          · simp [hf]
          all_goals simp_all
    · simp only [sizeL] at hs
      have hv := ihV x (encTail xs ++ ']' :: r) (by omega) (delim_tail xs r)
      rw [parseItems, List.append_assoc, hv]
      cases xs with
      | nil => simp [encTail]
      | cons y ys =>
        have hi := ihI y ys r (by simp only [sizeL] at hs ⊢; omega)
        simp only [encTail, List.cons_append, List.append_assoc] at hi ⊢
        simp [hi]
    · simp only [sizeF] at hs
      have hv := ihV v (encObjTail kvs ++ '}' :: r) (by omega) (delim_objTail kvs r)
      simp only [encStr, List.cons_append, List.append_assoc, List.nil_append]
      rw [parseFields, parseStr_esc]
      simp only [hv]
      cases kvs with
      | nil => simp [encObjTail]
      | cons kv' kvs =>
        obtain ⟨k', v'⟩ := kv'
        have hf := ihF k' v' kvs r (by simp only [sizeF] at hs ⊢; omega)
        simp only [encObjTail, encStr, List.cons_append, List.append_assoc, List.nil_append] at hf ⊢
        simp [hf]

theorem size_all : ∀ n : Nat,
    (∀ j : J, j.size < n → j.size ≤ j.enc.length) ∧
    (∀ xs : List J, sizeL xs < n → sizeL xs ≤ (encTail xs).length) ∧
    (∀ kvs : List (String × J), sizeF kvs < n → sizeF kvs ≤ (encObjTail kvs).length)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihV, ihL, ihF⟩ := size_all n
    refine ⟨fun j hs => ?_, fun xs hs => ?_, fun kvs hs => ?_⟩
    · cases j with
      | arr xs =>
        cases xs with
        | nil => simp [J.size, sizeL, J.enc]
        | cons x xs =>
          simp only [J.size, sizeL] at hs ⊢
          have h1 := ihV x (by omega)
          have h2 := ihL xs (by omega)
          simp only [J.enc, List.length_cons, List.length_append]
          omega
      | obj kvs =>
        cases kvs with
        | nil => simp [J.size, sizeF, J.enc]
        | cons kv kvs =>
          obtain ⟨k, v⟩ := kv
          simp only [J.size, sizeF] at hs ⊢
          have h1 := ihV v (by omega)
          have h2 := ihF kvs (by omega)
          simp only [J.enc, List.length_cons, List.length_append]
          omega
      | _ => simp [J.size]
    · cases xs with
      | nil => simp [sizeL]
      | cons x xs =>
        simp only [sizeL] at hs ⊢
        have h1 := ihV x (by omega)
        have h2 := ihL xs (by omega)
        simp only [encTail, List.length_cons, List.length_append]
        omega
    · cases kvs with
      | nil => simp [sizeF]
      | cons kv kvs =>
        obtain ⟨k, v⟩ := kv
        simp only [sizeF] at hs ⊢
        have h1 := ihV v (by omega)
        have h2 := ihF kvs (by omega)
        simp only [encObjTail, List.length_cons, List.length_append]
        omega

theorem size_le (j : J) : j.size ≤ j.enc.length := (size_all (j.size + 1)).1 j (by omega)

/-- **The encoding round-trips.** -/
theorem parse_enc (j : J) : parse (J.enc j) = some j := by
  unfold parse
  have := (parse_all (j.enc.length + 1)).1 j [] (by have := size_le j; omega) (fun _ h => by cases h)
  rw [List.append_nil] at this
  rw [this]

end Mochi.Forge.Json

namespace Mochi.Forge.Json
-- Brute-force evidence for `parse_enc`.
def samples : List J :=
  [.null, .bool true, .bool false, .num 0, .num 9, .num 10, .num 1234567890,
   .str "", .str "a\"b\\c\n\t\u0001é😀/", .arr [], .arr [.num 1, .arr [], .obj []],
   .obj [("a", .num 1), ("", .str "x"), ("k\"", .arr [.null, .bool false])],
   .arr [.obj [("x", .arr [.arr [.num 0]])], .str "}", .str "]", .str ","]]
-- The parsed value re-encodes to the same text (a different value would not).
#guard samples.all fun j => (parse (J.enc j)).map J.enc == some (J.enc j)
#guard (List.range 2000).all fun n => match parse (J.enc (.num n)) with | some (.num m) => m == n | _ => false
#guard (List.range 200).all fun n => match parse (J.enc (.str (String.singleton (Char.ofNat n)))) with
  | some (.str s) => s == String.singleton (Char.ofNat n) | _ => false
end Mochi.Forge.Json
