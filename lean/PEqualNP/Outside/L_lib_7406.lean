import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7406 : let glue3Col : ∀ (n : ℕ), (Fin n → Fin n → Prop) → (Fin 1 → Fin n) →
    ∀ (m : ℕ), (Fin m → Fin m → Prop) → (Fin 1 → Fin m → Prop) → Prop :=
  fun n adjL b m adjR cut =>
    ∃ (cL : Fin n → Fin 3) (cR : Fin m → Fin 3),
      (∀ u v : Fin n, adjL u v → cL u ≠ cL v) ∧
      (∀ x y : Fin m, adjR x y → cR x ≠ cR y) ∧
      (∀ (t : Fin 1) (x : Fin m), cut t x → cL (b t) ≠ cR x)
∀ (n₁ n₂ : ℕ) (adj₁ : Fin n₁ → Fin n₁ → Prop) (adj₂ : Fin n₂ → Fin n₂ → Prop)
    (b₁ : Fin 1 → Fin n₁) (b₂ : Fin 1 → Fin n₂),
  let P₁ : (Fin 1 → Fin 3) → Prop := fun c =>
    ∃ col : Fin n₁ → Fin 3, (∀ u v : Fin n₁, adj₁ u v → col u ≠ col v) ∧ (∀ t : Fin 1, col (b₁ t) = c t)
  let P₂ : (Fin 1 → Fin 3) → Prop := fun c =>
    ∃ col : Fin n₂ → Fin 3, (∀ u v : Fin n₂, adj₂ u v → col u ≠ col v) ∧ (∀ t : Fin 1, col (b₂ t) = c t)
  (¬ ∀ c : Fin 1 → Fin 3, P₁ c ↔ P₂ c) →
  ∃ (adjR : Fin 3 → Fin 3 → Prop) (cut : Fin 1 → Fin 3 → Prop),
    (∀ x y : Fin 3, adjR x y → adjR y x) ∧
    (∀ x : Fin 3, ¬ adjR x x) ∧
    ¬ (glue3Col n₁ adj₁ b₁ 3 adjR cut ↔ glue3Col n₂ adj₂ b₂ 3 adjR cut) := by
  dsimp only
  intro n₁ n₂ adj₁ adj₂ b₁ b₂ hne
  have key : ∀ (n : ℕ) (adj : Fin n → Fin n → Prop) (b : Fin 1 → Fin n) (c : Fin 1 → Fin 3),
      (∃ col : Fin n → Fin 3, (∀ u v : Fin n, adj u v → col u ≠ col v) ∧
        (∀ t : Fin 1, col (b t) = c t)) ↔
      (∃ col : Fin n → Fin 3, ∀ u v : Fin n, adj u v → col u ≠ col v) := by
    intro n adj b c
    constructor
    · rintro ⟨col, h, -⟩
      exact ⟨col, h⟩
    · rintro ⟨col, h⟩
      refine ⟨fun u => Equiv.swap (col (b 0)) (c 0) (col u), ?_, ?_⟩
      · intro u v huv heq
        exact h u v huv ((Equiv.swap (col (b 0)) (c 0)).injective heq)
      · intro t
        have ht : t = 0 := Subsingleton.elim t 0
        subst ht
        exact Equiv.swap_apply_left _ _
  have glue : ∀ (n : ℕ) (adj : Fin n → Fin n → Prop) (b : Fin 1 → Fin n),
      (∃ (cL : Fin n → Fin 3) (cR : Fin 3 → Fin 3),
        (∀ u v : Fin n, adj u v → cL u ≠ cL v) ∧
        (∀ x y : Fin 3, False → cR x ≠ cR y) ∧
        (∀ (t : Fin 1) (x : Fin 3), False → cL (b t) ≠ cR x)) ↔
      (∃ col : Fin n → Fin 3, ∀ u v : Fin n, adj u v → col u ≠ col v) := by
    intro n adj b
    constructor
    · rintro ⟨cL, -, h, -, -⟩
      exact ⟨cL, h⟩
    · rintro ⟨cL, h⟩
      exact ⟨cL, fun _ => 0, h, fun _ _ hf => hf.elim, fun _ _ hf => hf.elim⟩
  refine ⟨fun _ _ => False, fun _ _ => False, fun _ _ h => h, fun _ h => h, ?_⟩
  intro hiff
  apply hne
  intro c
  exact (key n₁ adj₁ b₁ c).trans ((glue n₁ adj₁ b₁).symm.trans
    (hiff.trans ((glue n₂ adj₂ b₂).trans (key n₂ adj₂ b₂ c).symm)))
