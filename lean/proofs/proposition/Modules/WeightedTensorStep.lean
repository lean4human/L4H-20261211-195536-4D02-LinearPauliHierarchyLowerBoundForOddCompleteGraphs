import TensorLaplacian

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology
open Filter

namespace PauliHierarchy

noncomputable def tensorFlipSum (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix (I → Fin 2) (I → Fin 2) ℂ :=
  ∑ i : I, ∑ j ∈ Finset.univ.erase i, (2 : ℝ) • (1 - tensorFlip i j)

noncomputable def casimirStep (I : Type*) [Fintype I] [DecidableEq I] (a : ℝ) :
    Matrix (I → Fin 2) (I → Fin 2) ℂ :=
  let m : ℝ := Fintype.card I
  let den : ℝ := (a + 2) * (a + 4)
  (1 - m * (m + 2) / den) • (1 : Matrix (I → Fin 2) (I → Fin 2) ℂ) +
    den⁻¹ • tensorFlipSum I

theorem casimirStep_pos {I : Type*} [Fintype I] [DecidableEq I] (a : ℝ) (ha : 0 ≤ a)
    (h : (Fintype.card I : ℝ) ≤ a + 1) : (casimirStep I a).PosSemidef := by
  unfold casimirStep
  dsimp only
  have hden : 0 < (a + 2) * (a + 4) := by positivity
  have hle : (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 2) ≤ (a + 2) * (a + 4) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hnonneg : 0 ≤ 1 - (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 2) / ((a + 2) * (a + 4)) :=
    sub_nonneg.mpr ((div_le_one hden).mpr hle)
  have hSum : (tensorFlipSum I).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro i _
    apply Matrix.posSemidef_sum
    intro j _
    exact (tensorFlip_sub_positive i j).smul (by norm_num : 0 ≤ (2 : ℝ))
  exact (Matrix.PosSemidef.one.smul hnonneg).add (hSum.smul (inv_nonneg.mpr hden.le))

theorem weightedTensor_step {I : Type*} [Fintype I] [DecidableEq I] (a : ℝ) (ha : 0 ≤ a) :
    weightedTensor (I := I) a = casimirStep I a * weightedTensor (a + 2) := by
  have hden : 0 < (a + 2) * (a + 4) := by positivity
  have hleft (x y : I → Fin 2) :
      (tensorFlipSum I * weightedTensor (I := I) (a + 2)) x y =
        ∑ i : I, ∑ j ∈ Finset.univ.erase i,
          (2 : ℂ) * (weightedTensor (a + 2) x y - weightedTensor (a + 2) (x ∘ Equiv.swap i j) y) := by
    simp only [tensorFlipSum, Finset.sum_mul, smul_mul_assoc, sub_mul, one_mul, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.sub_apply, tensorFlip_mul, Complex.real_smul, Complex.ofReal_ofNat]
  ext x y : 1
  have hscalar := weightedPolynomial_laplacian a ha (quaternionTensor x y)
    (Fintype.card I) (quaternionTensor_homogeneous x y)
  rw [weightedTensor_laplacian_apply (a + 2) (by linarith), ← hleft] at hscalar
  change (((a + 2) * (a + 4) : ℝ) : ℂ) * (weightedTensor a x y - weightedTensor (a + 2) x y) =
    (tensorFlipSum I * weightedTensor (I := I) (a + 2)) x y -
      ((Fintype.card I : ℂ) * ((Fintype.card I : ℂ) + 2)) * weightedTensor (a + 2) x y at hscalar
  simp only [casimirStep, add_mul, Matrix.smul_mul, one_mul, Matrix.add_apply, Matrix.smul_apply,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_inv, Complex.ofReal_natCast]
  push_cast at hscalar
  have hnz : (a + 2 : ℂ) * (a + 4 : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
  field_simp [hnz]
  linear_combination hscalar

end PauliHierarchy
