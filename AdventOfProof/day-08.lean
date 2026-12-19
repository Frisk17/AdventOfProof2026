-- Show various intuitionistic logic judgements hold in Heyting algebras

-- The operations come first, so that the axioms can be stated with notation
class Operations (A : Type) where
  below   : A → A → Prop
  meet : A → A → A
  join : A → A → A
  bot  : A
  top  : A
  imp  : A → A → A

infix:50  " ⊑ "   => Operations.below
infixr:60 " ⇒ "   => Operations.imp
infixl:65 " ⊔ "   => Operations.join
infixl:70 " ⊓ "   => Operations.meet
notation "⊥"      => Operations.bot
notation "⊤"      => Operations.top

class HeytingAlgebra (A : Type) extends Operations A where
  -- Poset
  below_refl    : ∀ {x : A}, x ⊑ x
  below_antisymm : ∀ {x y : A}, x ⊑ y → y ⊑ x → x = y
  below_trans   : ∀ {x y z : A}, x ⊑ y → y ⊑ z → x ⊑ z

  -- Lattice operations
  meet_lb₁ : ∀ {x y : A}, (x ⊓ y) ⊑ x
  meet_lb₂ : ∀ {x y : A}, (x ⊓ y) ⊑ y
  meet_glb : ∀ {x y z : A}, z ⊑ x → z ⊑ y → z ⊑ (x ⊓ y)

  join_ub₁ : ∀ {x y : A}, x ⊑ (x ⊔ y)
  join_ub₂ : ∀ {x y : A}, y ⊑ (x ⊔ y)
  join_lub : ∀ {x y z : A}, x ⊑ z → y ⊑ z → (x ⊔ y) ⊑ z

  -- Boundedness
  bot_least    : ∀ {x : A}, ⊥ ⊑ x
  top_greatest : ∀ {x : A}, x ⊑ ⊤

  -- Exponentials
  imp_app   : ∀ {x y : A}, ((x ⇒ y) ⊓ x) ⊑ y
  imp_curry : ∀ {z x y : A}, (z ⊓ x) ⊑ y → z ⊑ (x ⇒ y)


-- Challenges

namespace Challenge
open HeytingAlgebra

variable {A : Type} [HeytingAlgebra A]

-- Helper lemma to turn equalities into inequalities
theorem eq_to_below {x y : A} (h : x = y) : x ⊑ y := by
  subst h
  exact below_refl

-- ⊓ is commutative
theorem meet_comm {p q : A} : p ⊓ q = q ⊓ p :=
  have h0 : p ⊓ q ⊑ p := HeytingAlgebra.meet_lb₁
  have h1 : p ⊓ q ⊑ q := HeytingAlgebra.meet_lb₂
  have h2 : p ⊓ q ⊑ q ⊓ p := HeytingAlgebra.meet_glb h1 h0
  have h3 : q ⊓ p ⊑ p := HeytingAlgebra.meet_lb₂
  have h4 : q ⊓ p ⊑ q := HeytingAlgebra.meet_lb₁
  have h5 : q ⊓ p ⊑ p ⊓ q := HeytingAlgebra.meet_glb h3 h4
  below_antisymm h2 h5

-- Triple negation elimination - ¬¬¬p ⊢ ¬p
theorem tne {p : A} : ((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥ ⊑ p ⇒ ⊥ := by
  apply imp_curry
  have h : (((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥) ⊓ ((p ⇒ ⊥) ⇒ ⊥) ⊑ ⊥ := imp_app
  have h' : p ⊑ ((p ⇒ ⊥) ⇒ ⊥) := by
    apply imp_curry
    rw [meet_comm]
    apply imp_app
  have h'' : (((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥) ⊓ p ⊑ p := meet_lb₂
  have h''' := below_trans h'' h'
  have h'''' : (((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥) ⊓ p ⊑ (((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥) ⊓ ((p ⇒ ⊥) ⇒ ⊥) := by
    apply meet_glb
    · apply meet_lb₁
    · exact h'''
  apply below_trans h'''' h

theorem inf_below_inf_right {x y z : A} (h : y ⊑ z) : y ⊓ x ⊑ z ⊓ x := by
  apply meet_glb
  · apply below_trans (y := y)
    · apply meet_lb₁
    · exact h
  · apply meet_lb₂

theorem imp_curry' {z x y : A} (h : z ⊑ (x ⇒ y)) : (z ⊓ x) ⊑ y := by
  apply below_trans (y := (x ⇒ y) ⊓ x)
  · apply inf_below_inf_right
    exact h
  · apply imp_app

-- ⊓ distributes over ⊔
theorem meet_distrib_join {p q r : A} : p ⊓ (q ⊔ r) = p ⊓ q ⊔ p ⊓ r := by
  apply below_antisymm
  · rw [meet_comm]
    apply imp_curry'
    apply join_lub
    · apply imp_curry
      rw [meet_comm]
      apply join_ub₁
    · apply imp_curry
      rw [meet_comm]
      apply join_ub₂
  · apply join_lub
    · apply meet_glb
      · apply meet_lb₁
      · apply below_trans (y := q)
        · apply meet_lb₂
        · apply join_ub₁
    · apply meet_glb
      · apply meet_lb₁
      · apply below_trans (y := r)
        · apply meet_lb₂
        · apply join_ub₂

end Challenge
