import AxisSupport
import AxisCharacters
import FiniteWordPositivity

open scoped BigOperators symmDiff ComplexConjugate

namespace PauliHierarchy

noncomputable def axisMass {n : ℕ} (f : Finset (Fin n) → ℝ) (signs : Fin n → Bool) : ℝ :=
  (∑ s, f s * axisCharacter signs s) / (2 : ℝ) ^ n

theorem axisMass_reproduces {n : ℕ} (f : Finset (Fin n) → ℝ) (t : Finset (Fin n)) :
    (∑ signs : Fin n → Bool, axisMass f signs * axisCharacter signs t) = f t := by
  classical
  let D : ℝ := (2 : ℝ) ^ n
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have heq (s : Finset (Fin n)) : (s ∆ t = ∅) ↔ s = t := by
    constructor
    · intro h
      have hh := congrArg (fun u : Finset (Fin n) => u ∆ t) h
      change (s ∆ t) ∆ t = ⊥ ∆ t at hh
      rw [symmDiff_symmDiff_cancel_right, bot_symmDiff] at hh
      exact hh
    · rintro rfl
      simp
  have hsum : (∑ signs : Fin n → Bool, (∑ s, f s * axisCharacter signs s) *
      axisCharacter signs t) = f t * D := by
    simp_rw [Finset.sum_mul, mul_assoc, ← axisCharacter_symmDiff]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, axisCharacter_sum, heq]
    simp [D]
  change (∑ signs : Fin n → Bool, ((∑ s, f s * axisCharacter signs s) / D) *
    axisCharacter signs t) = f t
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hsum, mul_div_cancel_right₀ _ hD]

def supportTranslation {n : ℕ} (t : Finset (Fin n)) : Finset (Fin n) ≃ Finset (Fin n) where
  toFun s := s ∆ t
  invFun s := s ∆ t
  left_inv s := symmDiff_symmDiff_cancel_right t s
  right_inv s := symmDiff_symmDiff_cancel_right t s

theorem axisMass_nonnegative {n : ℕ} (f : Finset (Fin n) → ℝ)
    (positive : ∀ c : Finset (Fin n) → ℝ, 0 ≤ ∑ s, ∑ t, c s * f (s ∆ t) * c t)
    (signs : Fin n → Bool) : 0 ≤ axisMass f signs := by
  have hquad := positive (axisCharacter signs)
  have hfactor (s t : Finset (Fin n)) : axisCharacter signs s * f (s ∆ t) * axisCharacter signs t =
      f (s ∆ t) * axisCharacter signs (s ∆ t) := by
    rw [axisCharacter_symmDiff]
    ring
  simp_rw [hfactor] at hquad
  have hrow (s : Finset (Fin n)) : (∑ t, f (s ∆ t) * axisCharacter signs (s ∆ t)) =
      ∑ t, f t * axisCharacter signs t := by
    simpa only [supportTranslation, Equiv.coe_fn_mk, symmDiff_comm s] using
      (supportTranslation s).sum_comp (fun t => f t * axisCharacter signs t)
  simp_rw [hrow] at hquad
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hquad
  have hcount : 0 < (Fintype.card (Finset (Fin n)) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Finset (Fin n)))
  exact div_nonneg (nonneg_of_mul_nonneg_right hquad hcount) (by positivity)

end PauliHierarchy
