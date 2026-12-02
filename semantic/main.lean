inductive C where
  | left
  | right
  | add
  | sub
  | comma
  | dot
  deriving DecidableEq, Repr

inductive Prog where
  | ε
  | cons (c: C) (rest: Prog)
  | loop (body rest: Prog)
  deriving DecidableEq, Repr

infixr:65 " ::: " => Prog.cons
notation:65 "⟦" body "⟧" rest:67 => Prog.loop body rest

@[simp]
def Prog.append: Prog -> Prog -> Prog
  | .ε, s => s
  |  c ::: s₁, s₂ => c ::: (Prog.append s₁ s₂)
  |  ⟦s₁⟧s₂, s₃ => ⟦s₁⟧(Prog.append s₂ s₃)

infixr:60 " ++ₚ " => Prog.append

inductive Conf (b : {N // N > 0}) (n : Nat) where
  | abort
  | state (s : Prog) (t : Vector (BitVec b) n) (p : (Fin t.size))
  deriving DecidableEq, Repr

notation:max "⟪" s "; " t "; " p "⟫" => Conf.state s t p

inductive Label (b : Nat) where
  | τ
  | input (i: BitVec b)
  | output (o: BitVec b)
  deriving DecidableEq, Repr

inductive Step {b n} : Conf b n -> Label b -> Conf b n -> Prop
  | left {s t p} (h : 0 < p.val):
    Step ⟪.left ::: s; t; p⟫ .τ ⟪s; t; ⟨p.val - 1, by omega⟩⟫
  | left_abort {s t p} (h : p.val = 0) :
    Step ⟪.left ::: s; t; p⟫ .τ .abort

  | right {s t p} (h : p.val + 1 < t.size) :
      Step ⟪.right ::: s; t; p⟫ .τ ⟪s; t; ⟨p + 1, by omega⟩⟫
  | right_abort {s t p} (h : p.val + 1 = t.size) :
      Step ⟪.right ::: s; t; p⟫ .τ .abort

  | add {s t p} :
    Step ⟪.add ::: s; t; p⟫
    .τ
    (
      let t' := t.set p ((t[p]) + 1)
      ⟪s; t'; p⟫
    )

  | sub {s t p} :
    Step ⟪.sub ::: s; t; p⟫
    .τ
    (
      let t' := t.set p ((t[p]) - 1)
      ⟪s; t'; p⟫
    )

  | loop{s₁ s₂ t p} (h : t[p] ≠ 0) :
    Step ⟪⟦s₁⟧s₂; t; p⟫
    .τ
    ⟪s₁ ++ₚ (⟦s₁⟧s₂); t; p⟫

  | loop_exit{s₁ s₂ t p} (h : t[p] = 0) :
    Step ⟪⟦s₁⟧s₂; t; p⟫
    .τ
    ⟪s₂; t; p⟫

  | comma{s t p i} :
    Step ⟪.comma ::: s; t; p⟫
    (.input i)
    (
      let t' := t.set p i
      ⟪s; t'; p⟫
    )

  | dot{s t p} :
    Step ⟪.dot ::: s; t; p⟫
    (.output (t[p]))
    ⟪s; t; p⟫

theorem ε_stuck : ¬ Step ⟪.ε; t; p⟫ α C' := by
  intro h
  cases h

theorem abort_stuck : ¬ Step .abort α C' := by
  intro h
  cases h

theorem append_ε : s ++ₚ .ε = s := by
  induction s with
  | ε => rfl
  | cons s₁ s₂ ih => simp [Prog.append, ih]
  | loop s₁ s₂ _ ih => simp [Prog.append, ih]

theorem append_associative (s₁ s₂ s₃: Prog) : s₁ ++ₚ (s₂ ++ₚ s₃) = (s₁ ++ₚ s₂) ++ₚ s₃ := by
  induction s₁ with
  | ε => simp [Prog.append]
  | cons s₁ s₂ ih => simp [Prog.append, ih]
  | loop s₁ s₂ body rest => simp [Prog.append, rest]

theorem progress
  {n b : {N // N > 0}}
  {t : Vector (BitVec b) n}
  {p : Fin t.size}
  {i: BitVec b}
  : s ≠ .ε → ∃ α C, Step ⟪s; t; p⟫ α C := by
  intro s_not_ε
  cases s with
  | ε => contradiction
  | cons c r =>
    cases c with
      | left =>
        by_cases h' : p.val = 0
        · exact ⟨_, _, Step.left_abort h'⟩
        · have h'' : p.val > 0 := by omega
          exact ⟨_, _, Step.left h''⟩
      | right =>
        by_cases h' : p.val + 1 = t.size
        · exact ⟨_, _, Step.right_abort h'⟩
        · have h'' : p.val + 1 < t.size := by omega
          exact ⟨_, _, Step.right h''⟩

      | add   => exact ⟨_, _, Step.add⟩
      | sub   => exact ⟨_, _, Step.sub⟩
      | comma => exact ⟨(.input i), _, Step.comma⟩
      | dot   => exact ⟨_, _, Step.dot⟩

  | loop body r =>
    by_cases h' : (t[p]) = 0
    · exact ⟨_, _, Step.loop_exit h'⟩
    · exact ⟨_, _, Step.loop h'⟩

theorem step_det {b} {C C' C'' : Conf b n} {α : Label b} : Step C α C' → Step C α C'' → C' = C'' := by
  intro h₁ h₂
  cases h₁ <;> cases h₂ <;> try (first | rfl | omega | contradiction)

inductive Steps {b} : Conf b n → List (Label b) → Conf b n → Prop
  | refl C : Steps C [] C
  | step {C₁ C₂ C₃ α w} : Step C₁ α C₂ → Steps C₂ w C₃ → Steps C₁ (α :: w) C₃

theorem empty_loop_diverges {n} (h : t[p] ≠ 0) : Step ⟪⟦.ε⟧s; t; p⟫ .τ ⟪⟦.ε⟧s; t; p⟫ := by
  exact Step.loop h

theorem non_empty_t {C : Conf b n} : C = ⟪s; t; p⟫ → t.size > 0 := by
  intro _
  exact p.pos

theorem stuck_iff_terminal {b : {N // N > 0}} {i : BitVec b} {C : Conf b n} :
    (∀ α C', ¬ Step C α C') ↔ (C = .abort ∨ ∃ t p, C = ⟪.ε; t; p⟫) := by
      cases C with
      | abort =>
        simp [abort_stuck]
      | state s t p =>
        cases s with
        | ε => simp [ε_stuck]
        | cons c rest =>
          simp
          cases c with
          | left =>
            by_cases h : p.val > 0
            · exact ⟨_, _, Step.left h⟩
            · have h'' : p.val = 0 := by omega
              exact ⟨_, _, Step.left_abort h''⟩
          | right =>
            by_cases h : p.val + 1 < t.size
            · exact ⟨_, _, Step.right h⟩
            · have h'' : p.val + 1 = t.size := by omega
              exact ⟨_, _, Step.right_abort h''⟩
          | add => exact ⟨_, _, Step.add⟩
          | sub => exact ⟨_, _, Step.sub⟩
          | comma => exact ⟨(.input i), _, Step.comma⟩
          | dot => exact ⟨_, _, Step.dot⟩
        | loop body rest =>
          simp
          by_cases h : t[p] = 0
          · exact ⟨_, _, Step.loop_exit h⟩
          · exact ⟨_, _, Step.loop h⟩

theorem step_preserves_size
    {b b' : {N // N > 0}}
    {n n' : Nat}
    {s s' : Prog}
    {t : Vector (BitVec b) n}
    {t' : Vector (BitVec b') n'}
    {p : Fin t.size} {p' : Fin t'.size}
    : Step ⟪s; t; p⟫ α ⟪s'; t'; p'⟫ → t.size = t'.size := by simp
