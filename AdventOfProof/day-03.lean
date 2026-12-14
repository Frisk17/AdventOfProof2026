import Init.Data.Function 
open Function (Surjective)

def ExistsNonFix (A : Type) : Type :=
  {f : A → A // ∀ x : A, x ≠ f x}

-- Challenges

theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f := by
  have ⟨ g, hg ⟩ := h₁
  let d x := g (f x x)
  intro hs
  have ⟨ x, hx ⟩ := hs d
  have h : f x x = g (f x x) := by conv => lhs; rw [hx]
  grind

theorem cantor {A : Type} (f : A → A → Bool) : ¬ Surjective f := by
  have h : ExistsNonFix Bool := ⟨ Bool.not, by grind ⟩
  apply lawvere h f
