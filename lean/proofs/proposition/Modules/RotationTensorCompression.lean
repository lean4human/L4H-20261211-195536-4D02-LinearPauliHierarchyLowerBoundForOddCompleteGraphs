import LocalRotationCompression
import WeightedTensorPositivity

open scoped BigOperators Matrix ComplexOrder
open MvPolynomial

namespace PauliHierarchy

abbrev PairedQubitIndex := Fin 2 × Fin 2

def pairTensorState {I : Type*} (x : I → PairedQubitIndex) (i : I × Fin 2) : Fin 2 :=
  if i.2 = 0 then (x i.1).1 else (x i.1).2

theorem quaternionTensor_pairTensorState {I : Type*} [Fintype I] (x y : I → PairedQubitIndex) :
    quaternionTensor (pairTensorState x) (pairTensorState y) =
      ∏ i, quaternionMatrix (x i).1 (y i).1 * quaternionMatrix (x i).2 (y i).2 := by
  simp [quaternionTensor, Fintype.prod_prod_type, Fin.prod_univ_two, pairTensorState]

noncomputable def weightedPairTensor (I : Type*) [Fintype I] (a : ℝ) :
    Matrix (I → PairedQubitIndex) (I → PairedQubitIndex) ℂ :=
  (weightedTensor (I := I × Fin 2) a).submatrix pairTensorState pairTensorState

noncomputable def pairTensorColumns {I : Type*} [Fintype I] (c : I → Fin 4) :
    Matrix (I → PairedQubitIndex) (I → Fin 3) ℂ :=
  fun x a => ∏ i, qubitPairColumn (c i) (x i) (a i)

noncomputable def weightedOverlapTensor (I : Type*) [Fintype I] (a : ℝ) :
    Matrix (I → Fin 3) (I → Fin 3) ℂ :=
  fun x y => weightedPolynomial a (∏ i, localOverlapPolynomial (x i) (y i))

theorem overlapTensor_prod_compress {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → Fin 3) :
    (4 : QuaternionPolynomial) ^ Fintype.card I * (∏ i, localOverlapPolynomial (a i) (b i)) =
      ∑ c : I → Fin 4, ∑ x : I → PairedQubitIndex, ∑ y : I → PairedQubitIndex,
        C (star (pairTensorColumns c x b)) *
          quaternionTensor (pairTensorState x) (pairTensorState y) * C (pairTensorColumns c y a) := by
  classical
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp_rw [localOverlapPolynomial_compress, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [Finset.prod_mul_distrib, ← map_prod, ← star_prod, pairTensorColumns,
    quaternionTensor_pairTensorState]

theorem weightedOverlapTensor_compress {I : Type*} [Fintype I] [DecidableEq I] (a : ℝ) :
    ((4 : ℝ) ^ Fintype.card I) • weightedOverlapTensor I a =
      (∑ c : I → Fin 4, (pairTensorColumns c)ᴴ * weightedPairTensor I a * pairTensorColumns c)ᵀ := by
  classical
  ext p q : 1
  have he := congrArg (weightedPolynomial a) (overlapTensor_prod_compress p q)
  have hh : (4 : QuaternionPolynomial) ^ Fintype.card I = C ((4 : ℂ) ^ Fintype.card I) := by
    rw [map_pow, map_ofNat]
  rw [hh, ← smul_eq_C_mul, map_smul] at he
  simp only [Matrix.smul_apply, weightedOverlapTensor, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_ofNat, weightedPairTensor, Matrix.submatrix_apply, weightedTensor]
  simp only [smul_eq_mul] at he
  refine he.trans ?_
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have hcoeff (u v : ℂ) (p : QuaternionPolynomial) : C u * p * C v = u • (v • p) := by
    simp only [smul_eq_C_mul]
    ring
  rw [hcoeff, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem weightedOverlapTensor_pos {I : Type*} [Fintype I] [DecidableEq I] (a : ℝ)
    (ha : 0 ≤ a) (h : 2 * (Fintype.card I : ℝ) ≤ a + 1) :
    (weightedOverlapTensor I a).PosSemidef := by
  classical
  have hP : (weightedPairTensor I a).PosSemidef := by
    apply Matrix.PosSemidef.submatrix
    apply weightedTensor_pos
    · rw [Fintype.card_prod, Fintype.card_fin]
      exact ⟨Fintype.card I, by omega⟩
    · exact ha
    · simpa [Fintype.card_prod, mul_comm] using h
  have hsum : (∑ c : I → Fin 4, (pairTensorColumns c)ᴴ * weightedPairTensor I a *
      pairTensorColumns c).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro c _
    exact hP.conjTranspose_mul_mul_same _
  have ht := hsum.transpose
  rw [← weightedOverlapTensor_compress a] at ht
  have hscaled := ht.smul (show 0 ≤ (((4 : ℝ) ^ Fintype.card I)⁻¹) by positivity)
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hscaled

end PauliHierarchy
