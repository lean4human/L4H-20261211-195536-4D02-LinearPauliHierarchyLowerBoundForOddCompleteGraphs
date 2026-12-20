import FirstUpper
import FirstMoment

open scoped BigOperators

namespace PauliHierarchy

theorem objective_firstMoment {n : ℕ} (hn : 2 ≤ n) :
    objective (firstMoment (n := n)) = (n : ℝ) * ((n : ℝ) + 2) / 8 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (n : ℝ) - 1 ≠ 0 := by linarith
  have htriangle (a : Fin 3) :
      upperTriangle (fun i j : Fin n => (firstMoment [(i,a), (j,a)]).re) = -(n : ℝ) / 2 := by
    have h (i j : Fin n) :
        (if i < j then (firstMoment [(i,a), (j,a)]).re else 0) =
          (-(1 / ((n : ℝ) - 1))) * (if i < j then 1 else 0) := by
      by_cases hij : i < j
      · rw [ite_eq_left hij, ite_eq_left hij, mul_one]
        change (↑(pairMoment (i,a) (j,a)) : ℂ).re = _
        simp only [Complex.ofReal_re, pairMoment, ite_true, ite_eq_right (ne_of_lt hij)]
      · simp only [ite_eq_right hij, mul_zero]
    unfold upperTriangle
    simp_rw [h, ← Finset.mul_sum]
    rw [show (∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℝ) else 0) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 from triangle_count n]
    field_simp
  rw [objective_eq_triangle]
  simp only [htriangle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  ring

theorem relaxationValue_level_one {n : ℕ} (hn : 2 ≤ n) :
    relaxationValue n 1 = (n : ℝ) * ((n : ℝ) + 2) / 8 := by
  unfold relaxationValue
  have hmem : (n : ℝ) * ((n : ℝ) + 2) / 8 ∈
      {value : ℝ | ∃ moment : Word n → ℂ, Feasible 1 moment ∧ objective moment = value} :=
    ⟨firstMoment, firstMoment_feasible hn, objective_firstMoment hn⟩
  have hbound : ∀ x ∈ {value : ℝ | ∃ moment : Word n → ℂ, Feasible 1 moment ∧ objective moment = value},
      x ≤ (n : ℝ) * ((n : ℝ) + 2) / 8 := by
    rintro x ⟨moment, hf, rfl⟩
    exact objective_level_one_le hf
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨_, hbound⟩ hmem)

theorem relaxationValue_level_one_gap {n : ℕ} (hn : 2 ≤ n) :
    relaxationValue n 1 = exactValue n + 3 / 8 := by
  rw [relaxationValue_level_one hn]
  unfold exactValue
  ring

end PauliHierarchy
