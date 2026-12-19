namespace Ternary

inductive Tern where
  | N -- −1
  | Z -- 0
  | P -- +1
  deriving DecidableEq, Repr, Inhabited

open Tern

-- Gates

-- SUM `A ⊕ B`: addition mod 3
def sum : Tern → Tern → Tern
  | N, N => P | N, Z => N | N, P => Z
  | Z, b => b
  | P, N => Z | P, Z => P | P, P => N

-- CONS `A ⊠ B`: consensus
def cons : Tern → Tern → Tern
  | N, N => N
  | P, P => P
  | _, _ => Z

-- ANY `A ⊞ B`: saturating sum
def any : Tern → Tern → Tern
  | N, N => N | N, Z => N | N, P => Z
  | Z, b => b
  | P, N => Z | P, Z => P | P, P => P

-- Semantics

-- The integer a Tern stands for
def Tern.toInt : Tern → Int
  | N => -1
  | Z => 0
  | P => 1

-- Value of a little-endian list of Terns: `Σ dᵢ · 3ⁱ`
def val : List Tern → Int
  | [] => 0
  | d :: ds => d.toInt + 3 * val ds

-- Adders

-- Half adder: `(sum digit, carry)`
@[simp, grind =]
def halfAdd (a b : Tern) : Tern × Tern := (sum a b, cons a b)

-- Full adder
@[simp, grind =]
def fullAdd (a b c : Tern) : Tern × Tern :=
  let (s₁, c₁) := halfAdd a b
  let (s₂, c₂) := halfAdd s₁ c
  (s₂, any c₁ c₂)

-- Ripple-carry adder; little-endian
def add : Tern → List Tern → List Tern → List Tern
  | c, [], [] => [c]
  | c, a :: as, [] => (fullAdd a Z c).1 :: add (fullAdd a Z c).2 as []
  | c, [], b :: bs => (fullAdd Z b c).1 :: add (fullAdd Z b c).2 [] bs
  | c, a :: as, b :: bs => (fullAdd a b c).1 :: add (fullAdd a b c).2 as bs

-- a + b = sum + 3 * carry
@[simp, grind =]
theorem halfAdd_correct (a b : Tern) :
    a.toInt + b.toInt = (halfAdd a b).1.toInt + 3 * (halfAdd a b).2.toInt := by
  cases a <;> cases b <;> decide

-- a + b + c = sum + 3 * carry
@[simp, grind =]
theorem fullAdd_correct (a b c : Tern) :
    a.toInt + b.toInt + c.toInt =
      (fullAdd a b c).1.toInt + 3 * (fullAdd a b c).2.toInt := by
  cases a <;> cases b <;> cases c <;> decide


-- Consider the circuits built from the gates

inductive Circuit where
  | 𝕒 | 𝕓
  | sum (x y : Circuit)
  | cons (x y : Circuit)
  | any (x y : Circuit)

def Circuit.eval (u v : Tern) : Circuit → Tern
  | .𝕒 => u
  | .𝕓 => v
  | .sum x y => Ternary.sum (x.eval u v) (y.eval u v)
  | .cons x y => Ternary.cons (x.eval u v) (y.eval u v)
  | .any x y => Ternary.any (x.eval u v) (y.eval u v)

-- Circuits that only use `cons` and `any`
def Circuit.SumFree : Circuit → Prop
  | .𝕒 | .𝕓 => True
  | .sum _ _ => False
  | .cons x y | .any x y => x.SumFree ∧ y.SumFree

-- Challenges

@[simp, grind =]
theorem eval_𝕒 : Circuit.eval u v .𝕒 = u := by rfl
@[simp, grind =]
theorem eval_𝕓 : Circuit.eval u v .𝕓 = v := by rfl
@[simp, grind =]
theorem eval_sum :
    Circuit.eval u v (.sum x y) = Ternary.sum (x.eval u v) (y.eval u v) := by rfl
@[simp, grind =]
theorem eval_cons :
    Circuit.eval u v (.cons x y) = Ternary.cons (x.eval u v) (y.eval u v) := by rfl
@[simp, grind =]
theorem eval_any :
    Circuit.eval u v (.any x y) = Ternary.any (x.eval u v) (y.eval u v) := by rfl

@[simp, grind =]
theorem sum_n_n : sum N N = P := by rfl
@[simp, grind =]
theorem sum_n_z : sum N Z = N := by rfl
@[simp, grind =]
theorem sum_n_p : sum N P = Z := by rfl
@[simp, grind =]
theorem sum_z : sum Z x = x := by rfl
@[simp, grind =]
theorem sum_p_n : sum P N = Z := by rfl
@[simp, grind =]
theorem sum_p_z : sum P Z = P := by rfl
@[simp, grind =]
theorem sum_p_p : sum P P = N := by rfl

@[simp, grind =]
theorem cons_n_n : cons N N = N := by rfl
@[simp, grind =]
theorem cons_p_p : cons P P = P := by rfl
@[simp, grind =]
theorem cons_n_p : cons N P = Z := by rfl
@[simp, grind =]
theorem cons_p_n : cons P N = Z := by rfl
@[simp, grind =]
theorem cons_z : cons Z x = Z := by cases x <;> rfl
@[simp, grind =]
theorem z_cons : cons x Z = Z := by cases x <;> rfl

@[simp, grind =]
theorem any_n_n : any N N = N := by rfl
@[simp, grind =]
theorem any_n_z : any N Z = N := by rfl
@[simp, grind =]
theorem any_n_p : any N P = Z := by rfl
@[simp, grind =]
theorem any_z : any Z x = x := by rfl
@[simp, grind =]
theorem any_p_n : any P N = Z := by rfl
@[simp, grind =]
theorem any_p_z : any P Z = P := by rfl
@[simp, grind =]
theorem any_p_p : any P P = P := by rfl

@[simp, grind =]
theorem val_nil : val [] = 0 := by rfl
@[simp, grind =]
theorem val_cons : val (x :: xs) = x.toInt + 3 * (val xs) := by rfl

@[simp, grind =]
theorem nil_add_nil : add c [] [] = [c] := by rw [add]
@[simp, grind =]
theorem cons_add_nil : add c (x :: xs) [] = (fullAdd x Z c).1 :: add (fullAdd x Z c).2 xs [] := by rw [add]
@[simp, grind =]
theorem nil_add_cons : add c [] (y :: ys) = (fullAdd Z y c).1 :: add (fullAdd Z y c).2 [] ys := by rw [add]
@[simp, grind =]
theorem cons_add_cons : add c (x :: xs) (y :: ys) = (fullAdd x y c).1 :: add (fullAdd x y c).2 xs ys := by rw [add]

@[simp, grind =]
theorem toInt_n : N.toInt = -1 := by rfl
@[simp, grind =]
theorem toInt_z : Z.toInt = 0 := by rfl
@[simp, grind =]
theorem toInt_p : P.toInt = 1 := by rfl

-- Show that the ripple carry adder is correct
theorem add_correct (c : Tern) (xs ys : List Tern) :
    val (add c xs ys) = c.toInt + val xs + val ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => simp
    | cons y ys hyi =>
      simp
      rw [hyi]
      cases y <;> cases c <;> grind
  | cons x xs hi =>
    cases ys with
    | nil =>
      simp
      rw [hi]; clear hi
      cases x <;> cases c <;> grind
    | cons y ys =>
      simp
      rw [hi]; clear hi
      cases x <;> cases y <;> cases c <;> grind

theorem sum_free_p_p (c : Circuit) (hc : c.SumFree) : c.eval P P = P := by
  induction c with
  | 𝕒 => simp
  | 𝕓 => simp
  | sum _ _ _ => cases hc
  | cons x y hxi hyi =>
    rcases hc with ⟨ hcx, hcy ⟩
    specialize hxi hcx; specialize hyi hcy
    grind
  | any x y hxi hyi =>
    rcases hc with ⟨ hcx, hcy ⟩
    specialize hxi hcx; specialize hyi hcy
    grind

-- Show that `sum` is not buildable with any combination of `any` and `cons`
theorem sum_not_buildable :
    ¬ ∃ c : Circuit, c.SumFree ∧ (∀ u v, c.eval u v = sum u v) := by
  intro ⟨ c, ⟨ hs, hc ⟩ ⟩
  have h := sum_free_p_p c hs
  specialize hc P P
  simp_all

end Ternary
