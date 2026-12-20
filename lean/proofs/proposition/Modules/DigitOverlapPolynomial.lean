import LocalRotationCompression
import PauliStrings

open scoped BigOperators Matrix
open MvPolynomial

namespace PauliHierarchy

noncomputable def digitTracePolynomial (j : Fin 4) : QuaternionPolynomial :=
  C (if j = 0 then 1 else Complex.I) * X j

noncomputable def digitTraceProductPolynomial (a b : Fin 4) : QuaternionPolynomial :=
  C (Complex.I ^ digitPhase a b) * digitTracePolynomial (digitProduct a b)

theorem digitTraceProductPolynomial_zero_zero :
    digitTraceProductPolynomial 0 0 = X 0 := by
  simp [digitTraceProductPolynomial, digitTracePolynomial, digitPhase, digitProduct]

theorem digitTraceProductPolynomial_zero_left (j : Fin 4) :
    digitTraceProductPolynomial 0 j = digitTracePolynomial j := by
  simp [digitTraceProductPolynomial, digitProduct_left_zero, digitPhase]

theorem digitTraceProductPolynomial_zero_right (j : Fin 4) :
    digitTraceProductPolynomial j 0 = digitTracePolynomial j := by
  simp [digitTraceProductPolynomial, digitProduct_zero, digitPhase]

theorem localOverlapPolynomial_digits (a b : Fin 3) :
    localOverlapPolynomial a b =
      digitTraceProductPolynomial a.succ b.succ * digitTraceProductPolynomial 0 0 -
      digitTraceProductPolynomial a.succ 0 * digitTraceProductPolynomial 0 b.succ := by
  have hI : C (σ := Fin 4) Complex.I ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  fin_cases a <;> fin_cases b <;>
    simp [localOverlapPolynomial, digitTraceProductPolynomial, digitTracePolynomial, axisOrientation,
      digitPhase, digitProduct, Fin.ofNat, Fin.add_def, Fin.sum_univ_succ, Complex.I_sq,
      Complex.I_pow_three] <;>
    ring_nf <;> simp [hI] <;> ring

end PauliHierarchy
