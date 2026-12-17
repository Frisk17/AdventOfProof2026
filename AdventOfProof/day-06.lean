
-- Show that the functional programming definition of a monad
-- satisfies the monoidal definition of a monad

-- Endofunctors and their conditions
structure Functor₁ : Type 1 where
  fob       : Type → Type
  fmap      : ∀ {A B}, (A → B) → fob A → fob B
  fmap_id   : ∀ {A}, fmap (@id A) = @id (fob A)
  fmap_comp : ∀ {A B C} (f : A → B) (g : B → C), fmap (g ∘ f) = fmap g ∘ fmap f

-- Monoid objects, naturality conditions and monoid axioms
structure Monoid₁ : Type 1 where
  T           : Functor₁
  μ           : ∀ {A}, T.fob (T.fob A) → T.fob A
  η           : ∀ {A}, A → T.fob A
  μ_nat       : ∀ {A B} (f : A → B) (x : T.fob (T.fob A)),
                  μ (T.fmap (T.fmap f) x) = T.fmap f (μ x)
  η_nat       : ∀ {A B} (f : A → B) (a : A), T.fmap f (η a) = η (f a)
  assoc       : ∀ {A} (x : T.fob (T.fob (T.fob A))), μ (μ x) = μ (T.fmap μ x)
  left_unit   : ∀ {A} (x : T.fob A), μ (η x) = x
  right_unit  : ∀ {A} (x : T.fob A), μ (T.fmap η x) = x

-- Monads as defined by the Haskell wiki
structure Monad₁ : Type 1 where
  M           : Type → Type
  ret         : ∀ {A}, A → M A
  bind        : ∀ {A B}, M A → (A → M B ) → M B
  left_id     : ∀ {A B} (a : A) (k : A → M B), bind (ret a) k = k a
  right_id    : ∀ {A} (m : M A), bind m ret = m
  bind_assoc  : ∀ {A B C} (m : M A) (k : A → M B) (h : B → M C),
                      bind (bind m k) h = bind m (fun x => bind (k x) h)

-- Challenges

namespace MonadIsMonoid
variable (Mn : Monad₁)

theorem bind_cong {A B} (m : Mn.M A) {k k' : A → Mn.M B}
    (p : ∀ x, k x = k' x) : Mn.bind m k = Mn.bind m k' :=
        congrArg (Mn.bind m) (funext p)

-- Showing that monad functors are endofunctors (given to you)
def T : Functor₁ where
  fob       := Mn.M
  fmap      := fun f m => Mn.bind m (fun x => Mn.ret (f x))
  fmap_id   := funext fun m => Mn.right_id m
  fmap_comp := fun f g => funext fun m =>
      (bind_cong Mn m fun x => (Mn.left_id (f x) (fun y => Mn.ret (g y))).symm).trans
      (Mn.bind_assoc m _ _).symm

-- Monads are monoids of endofunctors
def monoid : Monoid₁ where
  T := MonadIsMonoid.T Mn

  μ := fun x => Mn.bind x fun y => y
  
  η := Mn.ret

  μ_nat f x := by
    dsimp [T] at x
    dsimp [T]
    repeat rw [Monad₁.bind_assoc]
    conv =>
      pattern fun _ => _
      ext x
      rw [Monad₁.left_id]

  η_nat f x := by
    dsimp [T]
    rw [Monad₁.left_id]

  assoc x := by
    dsimp [T] at x
    dsimp [T]
    repeat rw [Monad₁.bind_assoc]
    conv =>
      rhs
      pattern fun _ => _
      ext x
      rw [Monad₁.left_id]

  left_unit x := by rw [Monad₁.left_id Mn x (fun y => y)]

  right_unit x := by
    dsimp [T] at x
    dsimp [T]
    rw [Monad₁.bind_assoc]
    conv =>
      pattern fun _ => _
      ext x
      rw [Monad₁.left_id]
    rw [Monad₁.right_id]

end MonadIsMonoid

namespace MonoidIsMonad
variable (Mo : Monoid₁)

-- Monoids of endofunctors are monads
def monad : Monad₁ where
  M    := Mo.T.fob
  ret  := Mo.η

  bind x f := Mo.μ (Mo.T.fmap f x)

  left_id x f := by rw [Monoid₁.η_nat, Monoid₁.left_unit]

  right_id x := by rw [Monoid₁.right_unit]

  bind_assoc x f g := by
    rw [←Mo.μ_nat, Mo.assoc]
    repeat rw [←Function.comp_def]
    repeat rw [Mo.T.fmap_comp]
    repeat rw [Function.comp_apply]

end MonoidIsMonad
