import Mathlib

open scoped BigOperators ComplexConjugate

namespace PauliHierarchy

private noncomputable def centered {n : ℕ} (i k : Fin n) : ℝ :=
  (if k = i then 1 else 0) - 1 / (n : ℝ)

noncomputable def simplexFeature {n : ℕ} (i k : Fin n) : ℝ :=
  Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * centered i k

theorem simplex_inner {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (∑ k, simplexFeature i k * simplexFeature j k) =
      if i = j then 1 else -(1 / ((n : ℝ) - 1)) := by
  let r : ℝ := n
  have hnr : (2 : ℝ) ≤ r := by
    change (2 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hp : 0 < r := by linarith
  have hm : 0 < r - 1 := by linarith
  have hscale : Real.sqrt (r / (r - 1)) * Real.sqrt (r / (r - 1)) = r / (r - 1) :=
    Real.mul_self_sqrt (div_nonneg hp.le hm.le)
  have hcenter :
      (∑ k, centered i k * centered j k) = (if i = j then 1 else 0) - 1 / r := by
    let d (a k : Fin n) : ℝ := if k = a then 1 else 0
    have hsum (a : Fin n) : (∑ k, d a k) = 1 := by simp [d]
    have hprod : (∑ k, d i k * d j k) = if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp [d]
      · intro k _ hk
        simp [d, hk]
      · simp
    have hterm (k : Fin n) : centered i k * centered j k =
        d i k * d j k - d i k * (1 / r) - (1 / r) * d j k + (1 / r) * (1 / r) := by
      change (d i k - 1 / r) * (d j k - 1 / r) = _
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hsum, hsum, hprod]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change _ - 1 * (1 / r) - (1 / r) * 1 + r * ((1 / r) * (1 / r)) = _
    field_simp
    ring
  have hfeature (k : Fin n) : simplexFeature i k * simplexFeature j k =
      (r / (r - 1)) * (centered i k * centered j k) := by
    change (Real.sqrt (r / (r - 1)) * centered i k) *
      (Real.sqrt (r / (r - 1)) * centered j k) = _
    calc
      _ = (Real.sqrt (r / (r - 1)) * Real.sqrt (r / (r - 1))) *
          (centered i k * centered j k) := by ring
      _ = _ := by rw [hscale]
  simp_rw [hfeature]
  rw [← Finset.mul_sum, hcenter]
  change r / (r - 1) * ((if i = j then 1 else 0) - 1 / r) =
    if i = j then 1 else -(1 / (r - 1))
  by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;>
    field_simp; ring

theorem gram_nonnegative {I K : Type*} [Fintype I] [Fintype K]
    (rows : I → K → ℂ) (c : I → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i) * (∑ k, star (rows i k) * rows j k) * c j).re := by
  have h : (∑ i, ∑ j, star (c i) * (∑ k, star (rows i k) * rows j k) * c j) =
      ∑ k, star (∑ i, c i * rows i k) * (∑ j, c j * rows j k) := by
    let term (i j : I) (k : K) := star (c i) * (star (rows i k) * rows j k) * c j
    calc
      _ = ∑ i, ∑ j, ∑ k, term i j k := by
        simp only [term, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i, ∑ k, ∑ j, term i j k :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ k, ∑ i, ∑ j, term i j k := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [star_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [term, star_mul]
        ring
  rw [h, Complex.re_sum]
  exact Finset.sum_nonneg fun k _ => by
    let z := ∑ i, c i * rows i k
    change 0 ≤ (star z * z).re
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

end PauliHierarchy
