import AxisEnergy
import AxisFourier

open scoped BigOperators symmDiff ComplexConjugate

namespace PauliHierarchy

theorem axisCharacter_pair {n : ℕ} (signs : Fin n → Bool) (i j : Fin n) :
    axisCharacter signs ({i} ∆ {j}) = realAxisSign (signs i) * realAxisSign (signs j) := by
  rw [axisCharacter_symmDiff]
  simp [axisCharacter]

theorem axisSquare_ge_one_at_level_n {n : ℕ} (odd : Odd n) {moment : Word n → ℂ}
    (feasible : Feasible n moment) (a : Fin 3) : 1 ≤ axisSquare moment a := by
  classical
  let f (s : Finset (Fin n)) := (moment (axisWord a s.toList)).re
  let w (signs : Fin n → Bool) := axisMass f signs
  have hpositive (c : Finset (Fin n) → ℝ) : 0 ≤ ∑ s, ∑ t, c s * f (s ∆ t) * c t := by
    have h := feasible_psd_fintype feasible (fun s : Finset (Fin n) => axisWord a s.toList)
      (fun s => by
        have hc : s.card ≤ n := by simpa using s.card_le_univ
        simpa only [axisWord, List.length_map, Finset.length_toList] using hc)
      (fun s => (c s : ℂ))
    have hentry (s t : Finset (Fin n)) :
        (star (c s : ℂ) * moment ((axisWord a s.toList).reverse ++ axisWord a t.toList) *
          (c t : ℂ)).re = c s * f (s ∆ t) * c t := by
      have hword : (axisWord a s.toList).reverse ++ axisWord a t.toList =
          axisWord a (s.toList.reverse ++ t.toList) := by simp [axisWord, List.map_reverse]
      rw [hword, axis_moment_support_pair feasible a s t]
      simp [f, Complex.mul_re]
    simp only [Complex.re_sum, hentry] at h
    exact h
  have hw (signs : Fin n → Bool) : 0 ≤ w signs := axisMass_nonnegative f hpositive signs
  have hn : (∑ signs, w signs) = 1 := by
    simpa [w, axisCharacter, f, axisWord, feasible.1] using
      axisMass_reproduces f (∅ : Finset (Fin n))
  have hp (i j : Fin n) :
      (∑ signs : Fin n → Bool, w signs * (realAxisSign (signs i) * realAxisSign (signs j))) =
        (moment [(i, a), (j, a)]).re := by
    simp_rw [← axisCharacter_pair]
    change (∑ signs, axisMass f signs * axisCharacter signs ({i} ∆ {j})) = _
    rw [axisMass_reproduces]
    have h := axis_moment_support_pair feasible a ({i} : Finset (Fin n)) {j}
    simpa [f, axisWord] using (congrArg Complex.re h).symm
  have h := axis_distribution_bound odd w hw hn
  simpa only [axisSquare, hp] using h

theorem objective_level_n_le_exact {n : ℕ} (hn : 1 ≤ n) (odd : Odd n) {moment : Word n → ℂ}
    (feasible : Feasible n moment) : objective moment ≤ exactValue n :=
  objective_le_exact_of_axis_lower hn feasible (axisSquare_ge_one_at_level_n odd feasible)

end PauliHierarchy
