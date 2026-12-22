-- Semiring definitions

class Operations (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R

notation "𝟘" => Operations.zero
notation "𝟙" => Operations.one
infixl:65 " ⊞ " => Operations.add
infixl:70 " ⊠ " => Operations.mul

class Semiring (R : Type) extends Operations R where
  add_assoc : ∀ a b c : R, (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c)
  add_comm  : ∀ a b : R, a ⊞ b = b ⊞ a
  zero_add  : ∀ a : R, 𝟘 ⊞ a = a
  mul_assoc : ∀ a b c : R, (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c)
  one_mul   : ∀ a : R, 𝟙 ⊠ a = a
  mul_one   : ∀ a : R, a ⊠ 𝟙 = a
  zero_mul  : ∀ a : R, 𝟘 ⊠ a = 𝟘
  mul_zero  : ∀ a : R, a ⊠ 𝟘 = 𝟘
  mul_add   : ∀ a b c : R, a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c)
  add_mul   : ∀ a b c : R, (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c)

open Semiring

-- Natural numbers
instance : Semiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul

variable {R : Type} [Semiring R]

-- Sum of list of weights
def lsum : List R → R
  | []      => 𝟘
  | x :: xs => x ⊞ lsum xs

-- On a turn, you can take one step or two
inductive Move : Type where
  | one_step  : Move
  | two_step : Move

-- Weights for each of the jumps
structure Weights (R : Type) where
  one_step  : Nat → R
  two_step : Nat → R


def weight (W : Weights R) : Nat → List Move → R
  | _, [] => 𝟙
  | i, .one_step :: ms => W.one_step i ⊠ weight W (i + 1) ms
  | i, .two_step :: ms => W.two_step i ⊠ weight W (i + 2) ms


-- Brute forcing ways to climb n steps
def climbs : Nat → List (List Move)
  | 0 => [[]]
  | 1 => [[.one_step]]
  | n + 2 => ((climbs (n + 1)).map (.one_step :: ·))
                  ++ ((climbs n).map (.two_step :: ·))

-- `dp W n i` is the total weight of all the ways to climb n steps, starting from step i.
def dp (W : Weights R) : Nat → Nat → R
  | 0, _ => 𝟙
  | 1, i => W.one_step i
  | n + 2, i => (W.one_step i ⊠ dp W (n + 1) (i + 1)) ⊞ (W.two_step i ⊠ dp W n (i + 2))


def ones : Weights Nat := ⟨fun _ => 1, fun _ => 1⟩


-- Challenge

instance instZero : Zero R where
  zero := 𝟘

instance instAdd : Add R where
  add := (· ⊞ ·)

instance instAssociative : Std.Associative (fun (x y : R) => x + y) where
  assoc := add_assoc

instance instLawfulLeftIdentity : Std.LawfulLeftIdentity (fun (x y : R) => x + y) 𝟘 where
  left_id := zero_add

theorem add_eq_badd (x y : R) : x + y = x ⊞ y := by rfl

theorem lsum_eq_sum (xs : List R) : lsum xs = List.sum xs := by
  fun_induction lsum with
  | case1 => rfl
  | case2 x xs hi =>
    rw [List.sum_cons, add_eq_badd, hi]

theorem lsum_map_mul_left (xs : List α) (f : α → R) (y : R) :
    lsum (List.map (fun x => y ⊠ f x) xs) = y ⊠ lsum (List.map f xs) := by
  induction xs with
  | nil =>
    simp [lsum]
    rw [mul_zero]
  | cons x xs hi =>
    simp [lsum]
    rw [mul_add]
    rw [hi]

-- The DP computes the total weight of all the ways to climb, in every semiring
theorem dp_correct (W : Weights R) : ∀ (n i : Nat),
    dp W n i = lsum ((climbs n).map (weight W i)) := by
  intro n i
  fun_induction climbs generalizing i with
  | case1 =>
    rw [List.map_singleton, lsum, lsum, weight, add_comm, zero_add, dp]
  | case2 =>
    rw [List.map_singleton, weight, weight, mul_one,
      lsum, lsum, add_comm, zero_add, dp]
  | case3 n hi1 hi0 =>
    rw [dp, List.map_append, List.map_map, List.map_map]
    rw [lsum_eq_sum, List.sum_append]
    repeat rw [←lsum_eq_sum]
    conv =>
      pattern (occs := *) _ ∘ _ <;>
      (rw [Function.comp_def];
        ext xs;
        rw [weight])
    repeat rw [lsum_map_mul_left]
    rw [←hi0, ←hi1]
    repeat rw [add_eq_badd]

--  DP count over possible ways to climb the stairs
theorem dp_counts (n i : Nat) : dp ones n i = (climbs n).length := by
  rw [dp_correct]
  generalize climbs n = xs
  induction xs with
  | nil =>
    simp
    rw [lsum]
    rfl
  | cons x xs hi =>
    rw [List.map_cons, lsum]
    rw [hi]
    have h : weight ones i x = 𝟙 := by
      clear hi xs n
      induction x generalizing i with
      | nil => rw [weight]
      | cons y ys hi =>
        cases y
        · rw [weight, hi, mul_one]
          rfl
        · rw [weight, hi, mul_one]
          rfl
    rw [h]
    rw [List.length_cons, add_comm]
    rfl
