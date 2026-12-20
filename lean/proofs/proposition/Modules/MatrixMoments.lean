import PauliModel

open scoped BigOperators Matrix ComplexConjugate

namespace PauliHierarchy

def matrixWord {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (gate : Letter n → Matrix V V ℂ) (word : Word n) : Matrix V V ℂ :=
  (word.map gate).prod

def vectorPairing {V : Type*} [Fintype V] (left right : V → ℂ) : ℂ :=
  ∑ i, star (left i) * right i

theorem vectorPairing_adjoint {V : Type*} [Fintype V]
    (A : Matrix V V ℂ) (x y : V → ℂ) :
    vectorPairing x (Aᴴ *ᵥ y) = vectorPairing (A *ᵥ x) y := by
  unfold vectorPairing Matrix.mulVec dotProduct
  simp_rw [Matrix.conjTranspose_apply, Finset.mul_sum, star_sum, Finset.sum_mul, star_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem vectorPairing_refl_nonnegative {V : Type*} [Fintype V] (x : V → ℂ) :
    0 ≤ (vectorPairing x x).re := by
  change 0 ≤ (∑ i, conj (x i) * x i).re
  simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (x i).re, sq_nonneg (x i).im]

theorem matrixWord_append {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (gate : Letter n → Matrix V V ℂ) (u v : Word n) :
    matrixWord gate (u ++ v) = matrixWord gate u * matrixWord gate v := by
  simp [matrixWord, List.prod_append]

theorem matrixWord_reverse {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (gate : Letter n → Matrix V V ℂ) (hermitian : ∀ a, (gate a)ᴴ = gate a) (w : Word n) :
    matrixWord gate w.reverse = (matrixWord gate w)ᴴ := by
  induction w with
  | nil => simp [matrixWord]
  | cons a w ih =>
    rw [List.reverse_cons, matrixWord_append, ih]
    change (matrixWord gate w)ᴴ * (gate a * 1) = (gate a * matrixWord gate w)ᴴ
    rw [mul_one, Matrix.conjTranspose_mul, hermitian]

theorem vectorPairing_star {V : Type*} [Fintype V] (x y : V → ℂ) :
    star (vectorPairing x y) = vectorPairing y x := by
  simp only [vectorPairing, star_sum, star_mul, star_star]

theorem vectorPairing_sum_left {V ι : Type*} [Fintype V] [Fintype ι]
    (u : ι → V → ℂ) (v : V → ℂ) (c : ι → ℂ) :
    vectorPairing (fun a => ∑ i, c i * u i a) v = ∑ i, star (c i) * vectorPairing (u i) v := by
  simp only [vectorPairing, star_sum, star_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem vectorPairing_sum_right {V ι : Type*} [Fintype V] [Fintype ι]
    (v : V → ℂ) (u : ι → V → ℂ) (c : ι → ℂ) :
    vectorPairing v (fun a => ∑ i, c i * u i a) = ∑ i, vectorPairing v (u i) * c i := by
  simp only [vectorPairing, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def matrixMoment {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (gate : Letter n → Matrix V V ℂ) (ψ : V → ℂ) (w : Word n) : ℂ :=
  vectorPairing ψ (matrixWord gate w *ᵥ ψ)

theorem matrixMoment_feasible {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (gate : Letter n → Matrix V V ℂ) (ψ : V → ℂ) (normalized : vectorPairing ψ ψ = 1)
    (hermitian : ∀ a, (gate a)ᴴ = gate a) (square : ∀ a, gate a * gate a = 1)
    (anti : ∀ i a b, a ≠ b → gate (i, a) * gate (i, b) = -(gate (i, b) * gate (i, a)))
    (commute : ∀ i j a b, i ≠ j → gate (i, a) * gate (j, b) = gate (j, b) * gate (i, a))
    (level : ℕ) : Feasible level (matrixMoment gate ψ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [matrixMoment, matrixWord] using normalized
  · intro w _
    rw [matrixMoment, matrixMoment, matrixWord_reverse gate hermitian,
      vectorPairing_adjoint, vectorPairing_star]
  · intro size words _ coefficients
    let u (i : Fin size) := matrixWord gate (words i) *ᵥ ψ
    have hentry (i j : Fin size) : matrixMoment gate ψ ((words i).reverse ++ words j) =
        vectorPairing (u i) (u j) := by
      rw [matrixMoment, matrixWord_append, matrixWord_reverse gate hermitian,
        ← Matrix.mulVec_mulVec, vectorPairing_adjoint]
    let v (a : V) := ∑ i, coefficients i * u i a
    have hright (i : Fin size) : vectorPairing (u i) v =
        ∑ j, vectorPairing (u i) (u j) * coefficients j :=
      vectorPairing_sum_right (u i) u coefficients
    have hsum : vectorPairing v v = ∑ i, ∑ j,
        star (coefficients i) * vectorPairing (u i) (u j) * coefficients j := by
      calc
        _ = ∑ i, star (coefficients i) * vectorPairing (u i) v :=
          vectorPairing_sum_left u v coefficients
        _ = _ := by simp_rw [hright, Finset.mul_sum, mul_assoc]
    simp only [hentry, ← hsum]
    exact vectorPairing_refl_nonnegative v
  · intro left right _ a
    simp only [matrixMoment, matrixWord_append, show matrixWord gate [a, a] = gate a * gate a by
      simp [matrixWord], square, mul_one]
  · intro left right _ i a b hab
    simp only [matrixMoment, matrixWord_append, show ∀ x y, matrixWord gate [x, y] =
      gate x * gate y by intros; simp [matrixWord], anti i a b hab,
      mul_neg, neg_mul, Matrix.neg_mulVec, vectorPairing]
    simp [Finset.sum_neg_distrib]
  · intro left right _ i j a b hij
    simp only [matrixMoment, matrixWord_append, show ∀ x y, matrixWord gate [x, y] =
      gate x * gate y by intros; simp [matrixWord], commute i j a b hij]

end PauliHierarchy
