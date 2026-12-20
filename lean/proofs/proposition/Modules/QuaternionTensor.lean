import QuaternionMatrix
import CasimirOrder
import WeightedMomentLimit

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open MvPolynomial Filter

namespace PauliHierarchy

noncomputable def quaternionTensor {I : Type*} [Fintype I] (x y : I → Fin 2) : QuaternionPolynomial :=
  ∏ i, quaternionMatrix (x i) (y i)

noncomputable def weightedTensor {I : Type*} [Fintype I] (a : ℝ) : Matrix (I → Fin 2) (I → Fin 2) ℂ :=
  fun x y => weightedPolynomial a (quaternionTensor x y)

theorem quaternionTensor_homogeneous {I : Type*} [Fintype I] (x y : I → Fin 2) :
    (quaternionTensor x y).IsHomogeneous (Fintype.card I) := by
  unfold quaternionTensor
  have h := IsHomogeneous.prod (Finset.univ : Finset I)
    (fun i => quaternionMatrix (x i) (y i)) (fun _ => 1)
    (fun i _ => quaternionMatrix_homogeneous (x i) (y i))
  simpa using h

noncomputable def swapCoordinates {I : Type*} [DecidableEq I] (i j : I) : Equiv.Perm (I → Fin 2) where
  toFun x := x ∘ Equiv.swap i j
  invFun x := x ∘ Equiv.swap i j
  left_inv x := by funext k; simp
  right_inv x := by funext k; simp

theorem swapCoordinates_inverse {I : Type*} [DecidableEq I] (i j : I) :
    (swapCoordinates i j)⁻¹ = swapCoordinates i j := rfl

noncomputable def tensorFlip {I : Type*} [Fintype I] [DecidableEq I] (i j : I) : Matrix (I → Fin 2) (I → Fin 2) ℂ :=
  (swapCoordinates i j).permMatrix ℂ

theorem tensorFlip_mul {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix (I → Fin 2) (I → Fin 2) ℂ) (i j : I) (x y : I → Fin 2) :
    (tensorFlip i j * A) x y = A (x ∘ Equiv.swap i j) y := by
  classical
  simp [tensorFlip, Equiv.Perm.permMatrix, Matrix.mul_apply, PEquiv.toMatrix, swapCoordinates]

theorem tensorFlip_hermitian {I : Type*} [Fintype I] [DecidableEq I] (i j : I) :
    (tensorFlip (I := I) i j).IsHermitian := by
  change (tensorFlip i j)ᴴ = tensorFlip i j
  simp [tensorFlip, Matrix.conjTranspose_permMatrix, swapCoordinates_inverse]

theorem tensorFlip_squared {I : Type*} [Fintype I] [DecidableEq I] (i j : I) :
    tensorFlip i j * tensorFlip i j = (1 : Matrix (I → Fin 2) (I → Fin 2) ℂ) := by
  unfold tensorFlip
  have h := Matrix.permMatrix_mul (R := ℂ) (σ := (swapCoordinates i j)⁻¹) (τ := swapCoordinates i j)
  rw [inv_mul_cancel, Matrix.permMatrix_one, swapCoordinates_inverse] at h
  exact h.symm

theorem tensorFlip_sub_positive {I : Type*} [Fintype I] [DecidableEq I] (i j : I) :
    (1 - tensorFlip (I := I) i j).PosSemidef :=
  sub_involution_posSemidef _ (tensorFlip_hermitian i j) (tensorFlip_squared i j)

end PauliHierarchy
