import MatrixMoments
import TensorPauli

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

theorem feasible_of_matrix_functional {n k : ℕ}
    (L : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ] ℂ)
    (hunit : L 1 = 1) (hstar : ∀ A, L Aᴴ = star (L A))
    (hpos : ∀ (size : ℕ) (words : Fin size → Word n),
      (∀ i, (words i).length ≤ k) → ∀ coeff : Fin size → ℂ,
        let A := ∑ i, coeff i • matrixWord pauliGate (words i)
        0 ≤ (L (Aᴴ * A)).re) :
    Feasible k (fun word => L (matrixWord pauliGate word)) := by
  refine ⟨hunit, ?_, ?_, ?_, ?_, ?_⟩
  · intro w _
    change L (matrixWord pauliGate w.reverse) = star (L (matrixWord pauliGate w))
    rw [matrixWord_reverse pauliGate pauliGate_adjoint, hstar]
  · intro size words short coeff
    have hp := hpos size words short coeff
    dsimp only at hp
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul] at hp
    simp_rw [Finset.mul_sum, map_sum, Matrix.smul_mul, Matrix.mul_smul, map_smul, smul_eq_mul] at hp
    simp_rw [matrixWord_append, matrixWord_reverse pauliGate pauliGate_adjoint]
    have horder (i j : Fin size) :
        star (coeff i) * L ((matrixWord pauliGate (words i))ᴴ * matrixWord pauliGate (words j)) * coeff j =
        star (coeff i) * (coeff j * L ((matrixWord pauliGate (words i))ᴴ * matrixWord pauliGate (words j))) := by
      ring
    simpa only [horder] using hp
  · intro left right _ a
    simp only [matrixWord_append, show matrixWord pauliGate [a, a] = pauliGate a * pauliGate a by
      simp [matrixWord], pauliGate_square, mul_one]
  · intro left right _ i a b hne
    simp only [matrixWord_append, show ∀ x y : Letter n, matrixWord pauliGate [x, y] =
      pauliGate x * pauliGate y by intros; simp [matrixWord], pauliGate_anticomm i a b hne,
      mul_neg, neg_mul, map_neg, neg_add_cancel]
  · intro left right _ i j a b hne
    simp only [matrixWord_append, show ∀ x y : Letter n, matrixWord pauliGate [x, y] =
      pauliGate x * pauliGate y by intros; simp [matrixWord], pauliGate_commute i j a b hne]

end PauliHierarchy
