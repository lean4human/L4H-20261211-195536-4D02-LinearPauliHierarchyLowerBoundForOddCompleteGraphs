import TensorDerivatives
import QuaternionNormMoments
import TensorPauli

open scoped BigOperators Matrix
open MvPolynomial

namespace PauliHierarchy

noncomputable def quaternionCoefficient (j : Fin 4) : QubitMatrix :=
  if h : j = 0 then 1 else Complex.I • localPauli (j.pred h)

noncomputable def quaternionMatrix : Matrix (Fin 2) (Fin 2) QuaternionPolynomial :=
  fun x y => ∑ j : Fin 4, C (quaternionCoefficient j x y) * X j

theorem quaternionMatrix_homogeneous (x y : Fin 2) :
    (quaternionMatrix x y).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

theorem quaternionMatrix_pderiv (c : Fin 4) (x y : Fin 2) :
    pderiv c (quaternionMatrix x y) = C (quaternionCoefficient c x y) := by
  classical
  simp only [quaternionMatrix, map_sum]
  rw [Finset.sum_eq_single c]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem quaternion_pair_derivative (x y w z : Fin 2) :
    (∑ c : Fin 4, quaternionCoefficient c x y * quaternionCoefficient c w z) =
      2 * ((1 : QubitMatrix) x y * (1 : QubitMatrix) w z -
        (1 : QubitMatrix) w y * (1 : QubitMatrix) x z) := by
  fin_cases x <;> fin_cases y <;> fin_cases w <;> fin_cases z <;>
    norm_num [quaternionCoefficient, localPauli, Fin.sum_univ_succ, Fin.pred, Matrix.one_apply,
      smul_eq_mul, Complex.I_mul_I]

theorem quaternion_pair_antisymmetry (x y w z : Fin 2) :
    quaternionMatrix x y * quaternionMatrix w z - quaternionMatrix w y * quaternionMatrix x z =
      quaternionNormSq * C ((1 : QubitMatrix) x y * (1 : QubitMatrix) w z -
        (1 : QubitMatrix) w y * (1 : QubitMatrix) x z) := by
  have hI : C (σ := Fin 4) Complex.I ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  fin_cases x <;> fin_cases y <;> fin_cases w <;> fin_cases z <;>
    simp [quaternionMatrix, quaternionNormSq, quaternionCoefficient, localPauli, Fin.sum_univ_succ,
      Fin.pred, smul_eq_mul] <;>
    (simp only [← map_mul, Complex.I_mul_I, map_neg, map_one] <;> ring_nf <;> simp [hI] <;> ring)

end PauliHierarchy
