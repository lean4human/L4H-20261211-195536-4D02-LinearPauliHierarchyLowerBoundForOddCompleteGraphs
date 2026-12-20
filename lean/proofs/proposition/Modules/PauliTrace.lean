import TensorPauli

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

def axisOrientation (a b c : Fin 3) : ℤ :=
  if a = b ∨ b = c ∨ c = a then 0
  else if b = a + 1 ∧ c = b + 1 then 1 else -1

theorem localPauli_trace (a : Fin 3) : (localPauli a).trace = 0 := by
  fin_cases a <;> norm_num [localPauli, Matrix.trace, Fin.sum_univ_two]

theorem localPauli_trace_pair (a b : Fin 3) : (localPauli a * localPauli b).trace =
    if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [localPauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem localPauli_trace_triple (a b c : Fin 3) :
    (localPauli a * localPauli b * localPauli c).trace = (2 : ℂ) * Complex.I * (axisOrientation a b c : ℂ) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [localPauli, axisOrientation, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I, Fin.add_def] <;> ring

noncomputable def angularPauli (θ : ℝ) (u : Fin 3 → ℝ) : QubitMatrix :=
  (Real.cos θ : ℂ) • (1 : QubitMatrix) +
    (Complex.I * (Real.sin θ : ℂ)) • ∑ a : Fin 3, (u a : ℂ) • localPauli a

theorem angularPauli_trace (θ : ℝ) (u : Fin 3 → ℝ) :
    (angularPauli θ u).trace = (2 : ℂ) * (Real.cos θ : ℂ) := by
  simp only [angularPauli, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_sum,
    localPauli_trace, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero, Fintype.card_fin]
  ring

theorem angularPauli_trace_axis (θ : ℝ) (u : Fin 3 → ℝ) (a : Fin 3) :
    (angularPauli θ u * localPauli a).trace = (2 : ℂ) * Complex.I * (Real.sin θ : ℂ) * (u a : ℂ) := by
  simp only [angularPauli, Matrix.add_mul, Matrix.smul_mul, one_mul, Matrix.trace_add,
    Matrix.trace_smul, localPauli_trace, smul_eq_mul, mul_zero, zero_add, Finset.sum_mul, Matrix.trace_sum]
  simp only [localPauli_trace_pair]
  rw [Finset.sum_eq_single a]
  · simp
    ring
  · intro b _ hb
    simp [hb]
  · simp

theorem angularPauli_trace_pair (θ : ℝ) (u : Fin 3 → ℝ) (a b : Fin 3) :
    (angularPauli θ u * localPauli a * localPauli b).trace =
      (Real.cos θ : ℂ) * (if a = b then 2 else 0) -
        (2 : ℂ) * (Real.sin θ : ℂ) * ∑ c : Fin 3, (u c : ℂ) * (axisOrientation c a b : ℂ) := by
  simp only [angularPauli, Matrix.add_mul, Matrix.smul_mul, one_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum, localPauli_trace_pair,
    localPauli_trace_triple]
  have hsum (c : Fin 3) : (u c : ℂ) * ((2 : ℂ) * Complex.I * (axisOrientation c a b : ℂ)) =
      ((2 : ℂ) * Complex.I) * ((u c : ℂ) * (axisOrientation c a b : ℂ)) := by ring
  simp_rw [hsum, ← Finset.mul_sum]
  linear_combination (2 : ℂ) * (Real.sin θ : ℂ) *
      (∑ c : Fin 3, (u c : ℂ) * (axisOrientation c a b : ℂ)) * Complex.I_sq

end PauliHierarchy
