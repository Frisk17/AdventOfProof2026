inductive Alphabet : Type where
  | star : Alphabet   
  | P : Alphabet
  | Q : Alphabet
  deriving DecidableEq, Repr

open Alphabet

inductive StarOnly : List Alphabet → Prop where
  | base : StarOnly []
  | cons (z : List Alphabet) : StarOnly z → StarOnly (z ++ [star])

inductive Theorem : List Alphabet → Type where
  | Axiom {z : List Alphabet} :
      StarOnly z → Theorem (z ++ P :: Q :: z)
  | Production {x y z s : List Alphabet} : StarOnly x → StarOnly y → StarOnly z →
      Theorem s → s = x ++ P :: (y ++ Q :: z) →
      Theorem (x ++ P :: (y ++ star :: Q :: (z ++ [star])))

-- The gap in `Model`: the third entry, in terms of the first two
def f (m n : Nat) : Nat := m + n

inductive Model : Nat × Nat × Nat → Type where
  | pqpred {m n : Nat} : Model (m, n, f m n)

def fwd {s : List Alphabet} (h : Theorem s) : Σ m : Nat × Nat × Nat, Model m :=
  match h with
  | .Axiom (z := z) hz =>
    let n := z.length
    ⟨ (n, 0, n), Model.pqpred ⟩
  | .Production (x := x) (y := y) _ _ _ _ _ =>
    let m := x.length
    let n := y.length
    ⟨ (m, n + 1, m + n + 1), .pqpred ⟩

theorem star_only_of_replicate : StarOnly (List.replicate n star) := by
  induction n with
  | zero =>
    rw [List.replicate_zero]
    apply StarOnly.base
  | succ n hi =>
    rw [List.replicate_succ']
    apply StarOnly.cons
    apply hi

def bwd' {m n o : Nat} (model : Model (m, n, o)) :
    Σ s : List Alphabet,
      {t : Theorem s //
        s = List.replicate m star ++ P ::
          (List.replicate n star ++ Q :: List.replicate (m + n) star) ∧
        (fwd t).fst = (m, n, m + n)} :=
  match _ : model with
  | .pqpred (m := m) (n := n) =>
    match n with
    | 0 =>
      let z := List.replicate m star
      ⟨ z ++ P :: Q :: z, .Axiom star_only_of_replicate, rfl, by grind [fwd] ⟩
    | n + 1 =>
      let model' := Model.pqpred (m := m) (n := n)
      have ⟨ s, t, hs, ht ⟩ := bwd' model'
      let x := List.replicate m star
      let y := List.replicate n star
      let z := List.replicate (m + n) star
      have hy : List.replicate (n + 1) star = y ++ [star] := by rw [List.replicate_succ']
      have hz : List.replicate (m + (n + 1)) star = z ++ [star] := by
        rw [←Nat.add_assoc, List.replicate_succ']
      let s' := x ++ P :: (y ++ star :: Q :: (z ++ [star]))
      let t' := .Production (x := x) (y := y) (z := z) (s := s) star_only_of_replicate star_only_of_replicate star_only_of_replicate t (by grind)
      ⟨ s', t',
        by
          rw [hy, hz]
          grind,
        by grind [fwd] ⟩

def bwd {m n o : Nat} (model : Model (m, n, o)) : Σ s : List Alphabet, Theorem s :=
  have ⟨ s, t, _ ⟩ := bwd' model
  ⟨ s, t ⟩

theorem model_index_eq_sum (m : Model (a, b, c)) : c = a + b := by
  cases m
  rw [f]

def isomorphism : (a b c : Nat) → (p : Model (a, b, c)) →
    Σ' s : List Alphabet, Σ' p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) :=
  fun a b c p =>
    let x := List.replicate a star
    let y := List.replicate b star
    let z := List.replicate (a + b) star
    have hc := model_index_eq_sum p
    have ⟨ s, t, hs, ht ⟩ := bwd' p
    ⟨ s, t,
      ⟨
        by
          rw [bwd]
          grind,
        by
          rw [hc]
          apply ht
      ⟩ ⟩

-- Given: restates `isomorphism`, so that it can be checked
theorem isomorphism_holds (a b c : Nat) (p : Model (a, b, c)) :
    ∃ s, ∃ p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) :=
  let ⟨s, p2, h⟩ := isomorphism a b c p
  ⟨s, p2, h⟩
