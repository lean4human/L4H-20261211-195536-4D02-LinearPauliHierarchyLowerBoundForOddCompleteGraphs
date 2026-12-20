import QuaternionMatrix
import PauliTrace

open scoped BigOperators Matrix ComplexConjugate
open MvPolynomial

namespace PauliHierarchy

def antisymmetricQubit : QubitMatrix := !![0, 1; -1, 0]

def qubitPairColumn (tag : Fin 4) (x : Fin 2 × Fin 2) (axis : Fin 3) : ℂ :=
  if tag = 0 then (localPauli axis * antisymmetricQubit) x.1 x.2
  else if tag = axis.succ then antisymmetricQubit x.1 x.2 else 0

noncomputable def localOverlapPolynomial (a b : Fin 3) : QuaternionPolynomial :=
  (if a = b then X (0 : Fin 4) ^ 2 else 0) -
  X (0 : Fin 4) * (∑ c : Fin 3, C (axisOrientation c a b : ℂ) * X c.succ) +
  (X a.succ * X b.succ)

theorem localOverlapPolynomial_compress (a b : Fin 3) :
    (4 : QuaternionPolynomial) * localOverlapPolynomial a b =
      ∑ tag : Fin 4, ∑ x : Fin 2 × Fin 2, ∑ y : Fin 2 × Fin 2,
        C (star (qubitPairColumn tag x b)) *
          (quaternionMatrix x.1 y.1 * quaternionMatrix x.2 y.2) *
        C (qubitPairColumn tag y a) := by
  have hI : C (σ := Fin 4) Complex.I ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hI4 : C (σ := Fin 4) Complex.I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, hI]
    norm_num
  have hI6 : C (σ := Fin 4) Complex.I ^ 6 = -1 := by
    rw [show 6 = 4 + 2 by decide, pow_add, hI4, hI, one_mul]
  fin_cases a <;> fin_cases b <;>
    simp [localOverlapPolynomial, qubitPairColumn, antisymmetricQubit,
      quaternionMatrix, quaternionCoefficient, localPauli, axisOrientation,
      Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.mul_apply, Fin.pred, smul_eq_mul,
      Complex.conj_I, Fin.add_def] <;>
    ring_nf <;> simp [hI, hI4, hI6] <;> ring

end PauliHierarchy
