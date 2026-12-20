import ExactLevelReduction
import OddExactValue
import FirstValue

open scoped BigOperators

namespace PauliHierarchy

theorem objective_of_pair_correlation {n : ℕ} (hn : 2 ≤ n) (moment : Word n → ℂ)
    (hpair : ∀ (i j : Fin n) (a : Fin 3), i ≠ j →
      (moment [(i, a), (j, a)]).re = -(1 / ((n : ℝ) - 1))) :
    objective moment = (n : ℝ) * ((n : ℝ) + 2) / 8 := by
  rw [← objective_firstMoment hn]
  unfold objective
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij, hpair i j _ hij.ne, firstMoment, Complex.ofReal_re,
      pairMoment, ite_true, ite_eq_right hij.ne]
  · simp [hij]

theorem frozen_of_low_moment
    (witness : ∀ n k : ℕ, 3 ≤ n → Odd n → 1 ≤ k → 4 * k ≤ n + 1 →
      ∃ moment : Word n → ℂ, Feasible k moment ∧
        ∀ (i j : Fin n) (a : Fin 3), i ≠ j →
          (moment [(i, a), (j, a)]).re = -(1 / ((n : ℝ) - 1))) : LinearLevelBound := by
  apply frozen_of_exact_at_n_and_large_values
  · intro n hn ho
    exact relaxationValue_odd_at_n (by omega) ho
  · intro n k hn ho hk hw
    obtain ⟨moment, hf, hpair⟩ := witness n k hn ho hk hw
    unfold relaxationValue
    have hmem : (n : ℝ) * ((n : ℝ) + 2) / 8 ∈
        {value : ℝ | ∃ moment : Word n → ℂ, Feasible k moment ∧ objective moment = value} :=
      ⟨moment, hf, objective_of_pair_correlation (by omega) moment hpair⟩
    have hbound : ∀ x ∈ {value : ℝ | ∃ moment : Word n → ℂ, Feasible k moment ∧ objective moment = value},
        x ≤ (n : ℝ) * ((n : ℝ) + 2) / 8 := by
      rintro x ⟨m, hm, rfl⟩
      exact objective_level_one_le (feasible_of_le hk hm)
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hbound) (le_csSup ⟨_, hbound⟩ hmem)

end PauliHierarchy
