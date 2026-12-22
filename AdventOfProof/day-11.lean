inductive Actions (M : Type) where
| inp (m : M)
| out (m : M)

variable {M : Type}

def stop (t : List (Actions M)) : Prop := t = []

def inp (P : M → List (Actions M) → Prop) (t : List (Actions M)) : Prop := t = [] ∨ ∃ m t', P m t' ∧ t = Actions.inp m :: t'

def out (m : M) (P : List (Actions M) → Prop) (t : List (Actions M)) : Prop := t = [] ∨ ∃ t', P t' ∧ t = Actions.out m :: t'

inductive interleaves : (List (Actions M)) → (List (Actions M)) → List (Actions M) → Prop where
| nil : interleaves [] [] []
| cons_left (l m n) (h : interleaves l m n) (a : Actions M) : interleaves (a :: l) m (a :: n)
| cons_right (l m n) (h : interleaves l m n) (a : Actions M) : interleaves l (a :: m) (a :: n)

def par (P Q : List (Actions M) → Prop) (t : List (Actions M)) : Prop := ∃ t₁ t₂, P t₁ ∧ Q t₂ ∧ interleaves t₁ t₂ t

inductive isClosed : List (Actions M) → Prop where
| nil : isClosed []
| comm (t m) (h : isClosed t) : isClosed (.out m :: .inp m :: t)

def close (P : List (Actions M) → Prop) (t : List (Actions M)) : Prop := P t ∧ isClosed t

theorem interleaves_length (l m n : List (Actions M)) (h : interleaves l m n) : n.length = l.length + m.length := by
  induction h
  all_goals grind

@[grind .]
theorem not_isClosed_singleton (h : isClosed t) : t ≠ [x] := by
  cases h
  all_goals grind

theorem mem_interleaves (l m n : List (Actions M)) (hx : x ∈ m) (h : interleaves l m n) : x ∈ n := by
  induction h
  all_goals grind

theorem challenge (msg : M) (t : List (Actions M)) :
    close (par (inp (fun _ ↦ stop)) (out msg stop)) t ↔ t = [] ∨ t = [.out msg, .inp msg] := by
  constructor
  · intro h
    have ⟨ hpar, hclosed ⟩ := h
    rw [par] at hpar
    have ⟨ t₀, t₁, ⟨ h0, h1, h2 ⟩ ⟩ := hpar
    have hlength := interleaves_length _ _ _ h2
    rw [inp, out] at *
    match h0, h1 with
    | .inl h0, .inl h1 =>
      rw [h0, h1] at h2
      cases h2
      left
      rfl
    | .inr ⟨ msg', t₀', ht₀', h0 ⟩, .inr ⟨ t₁', ht₁', h1 ⟩ =>
      rw [stop] at *
      rw [ht₀'] at h0
      rw [ht₁'] at h1
      rw [h0, h1] at hlength h2
      simp at hlength
      have h : ∃ a b, t = [a, b] := by
        rcases t with nil | ⟨ a, t ⟩
        any_goals trivial
        rcases t with nil | ⟨ b, t ⟩
        any_goals trivial
        grind
      obtain ⟨ a, b, h ⟩ := h
      rw [h] at hclosed
      cases hclosed with
      | comm _ m =>
        have h' := mem_interleaves (x := Actions.out msg) _ _ _ (by simp) h2
        grind
    | .inl h0, .inr h1 =>
      have ⟨ t₁', ht₁', h1 ⟩ := h1
      rw [stop] at ht₁'
      rw [h0] at hlength
      rw [ht₁'] at h1
      rw [h1] at hlength
      simp at hlength
      have h : ∃ x, t = [x] := by rw [List.length_eq_one_iff] at hlength; trivial
      grind
    | .inr h0, .inl h1 =>
      have ⟨ msg', t₀', ht₀', h0 ⟩ := h0
      rw [stop] at ht₀'
      rw [ht₀'] at h0
      rw [h1, h0] at hlength
      simp at hlength
      have h : ∃ x, t = [x] := by rw [List.length_eq_one_iff] at hlength; trivial
      grind
  · intro h
    rcases h with h | h
    · rw [h, close, par]
      constructor
      · exists []; exists []
        constructor
        · simp [inp]
        · simp [out]
          apply interleaves.nil
      · apply isClosed.nil
    · rw [close, h]
      constructor
      · rw [par]
        exists [Actions.inp msg]; exists [Actions.out msg]
        constructor
        · simp [inp, stop]
        · simp [out, stop]
          apply interleaves.cons_right
          apply interleaves.cons_left
          apply interleaves.nil
      · apply isClosed.comm
        apply isClosed.nil
