import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_6466_aux

def pts : List ℕ := [0, 7, 9, 10, 21, 24, 27, 30, 33, 40, 43, 46, 50, 61]

def ztab : List (List ℕ) := [[0, 6, 8, 8, 20, 8, 26, 28, 1, 8, 42, 42, 48, 60], [6, 0, 15, 15, 5, 31, 31, 31, 37, 42, 15, 38, 55, 55], [8, 15, 0, 11, 29, 8, 11, 31, 41, 41, 41, 42, 58, 57], [8, 15, 11, 0, 31, 26, 26, 26, 42, 42, 42, 42, 58, 62], [20, 5, 29, 31, 0, 29, 31, 31, 53, 60, 57, 62, 55, 53], [8, 31, 8, 26, 29, 0, 26, 28, 57, 8, 58, 62, 58, 60], [26, 31, 11, 26, 31, 26, 0, 31, 57, 58, 11, 62, 58, 57], [28, 31, 31, 26, 31, 28, 31, 0, 62, 62, 62, 62, 62, 62], [1, 37, 41, 42, 53, 57, 57, 62, 0, 41, 41, 42, 51, 57], [8, 42, 41, 42, 60, 8, 58, 62, 41, 0, 42, 42, 58, 60], [42, 15, 41, 42, 57, 58, 11, 62, 41, 42, 0, 42, 58, 57], [42, 38, 42, 42, 62, 62, 62, 62, 42, 42, 42, 0, 62, 62], [48, 55, 58, 58, 55, 58, 58, 62, 51, 58, 58, 62, 0, 62], [60, 55, 57, 62, 53, 60, 57, 62, 57, 60, 57, 62, 62, 0]]

def P (a : Fin 14) : Fin 6 → Bool := fun i => (pts.getD a.val 0).testBit i.val

def Z (a b : Fin 14) : Fin 6 → Bool := fun i => ((ztab.getD a.val []).getD b.val 0).testBit i.val

theorem match_join (c : Fin 6 → Fin 3) (u v z : Fin 6 → Bool)
    (hz : ∀ i, u i = v i → z i = u i)
    (hu : ∀ i, c i = 2 ∨ c i = if u i then 1 else 0)
    (hv : ∀ i, c i = 2 ∨ c i = if v i then 1 else 0) :
    ∀ i, c i = 2 ∨ c i = if z i then 1 else 0 := by
  intro i
  rcases hu i with h | h
  · exact Or.inl h
  · rcases hv i with h' | h'
    · exact Or.inl h'
    · right
      have huv : u i = v i := by
        cases hu' : u i <;> cases hv' : v i <;> simp_all
      rw [hz i huv, h]

theorem hP : ∀ a : Fin 14, Nat.testBit ((1268860557 : Nat) + (2835675535 : Nat) * 4294967296)
    (∑ i : Fin 6, if P a i then 2 ^ (i : Nat) else 0) = true := by decide

theorem hZ : ∀ a b : Fin 14, a ≠ b → Nat.testBit ((1268860557 : Nat) + (2835675535 : Nat) * 4294967296)
    (∑ i : Fin 6, if Z a b i then 2 ^ (i : Nat) else 0) = false ∧ ∀ i, P a i = P b i → Z a b i = P a i := by
  decide

end PEqualNP.Outside.L_lib_6466_aux

theorem PEqualNP.Outside.L_lib_6466 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1268860557 : Nat) + (2835675535 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hx⟩ := h
  have hc : ∀ a : Fin 14, ∃ cube ∈ cover, ∀ i, cube i = 2 ∨ cube i = if PEqualNP.Outside.L_lib_6466_aux.P a i then 1 else 0 :=
    fun a => (hx (PEqualNP.Outside.L_lib_6466_aux.P a)).mp (PEqualNP.Outside.L_lib_6466_aux.hP a)
  choose g hgmem hgmatch using hc
  have inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    obtain ⟨hz0, hzj⟩ := PEqualNP.Outside.L_lib_6466_aux.hZ a b hne
    have hm := PEqualNP.Outside.L_lib_6466_aux.match_join (g a) (PEqualNP.Outside.L_lib_6466_aux.P a) (PEqualNP.Outside.L_lib_6466_aux.P b) (PEqualNP.Outside.L_lib_6466_aux.Z a b) hzj (hgmatch a)
      (by rw [hab]; exact hgmatch b)
    have h1 := (hx (PEqualNP.Outside.L_lib_6466_aux.Z a b)).mpr ⟨g a, hgmem a, hm⟩
    rw [hz0] at h1
    exact Bool.false_ne_true h1
  have hsub : Finset.univ.image g ⊆ cover := by
    intro c hc
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hc
    exact hgmem a
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj] at h2
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega
