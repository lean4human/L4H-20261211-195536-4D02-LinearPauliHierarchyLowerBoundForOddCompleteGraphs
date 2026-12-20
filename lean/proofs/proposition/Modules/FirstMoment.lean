import PauliModel
import SimplexGram

open scoped BigOperators ComplexConjugate

namespace PauliHierarchy

noncomputable def pairMoment {n : ℕ} (a b : Letter n) : ℝ :=
  if a.2 = b.2 then if a.1 = b.1 then 1 else -(1 / ((n : ℝ) - 1)) else 0

noncomputable def firstMoment {n : ℕ} : Word n → ℂ
  | [] => 1
  | [a, b] => pairMoment a b
  | _ => 0

private def shortWord {n : ℕ} : Word n → Option (Letter n)
  | [] => none
  | a :: _ => some a

private noncomputable def feature {n : ℕ} : Option (Letter n) → Option (Letter n) → ℝ
  | none, none => 1
  | some a, some x => if a.2 = x.2 then simplexFeature a.1 x.1 else 0
  | _, _ => 0

private theorem pairMoment_comm {n : ℕ} (a b : Letter n) :
    pairMoment a b = pairMoment b a := by
  unfold pairMoment
  by_cases h : a.2 = b.2 <;> by_cases k : a.1 = b.1 <;> simp [h, k, eq_comm]

private theorem firstMoment_gram {n : ℕ} (hn : 2 ≤ n)
    (u v : Word n) (hu : u.length ≤ 1) (hv : v.length ≤ 1) :
    firstMoment (u.reverse ++ v) =
      ∑ x, star (↑(feature (shortWord u) x) : ℂ) * ↑(feature (shortWord v) x) := by
  cases u with
  | nil =>
    cases v with
    | nil => simp [Fintype.sum_option, feature, firstMoment, shortWord]
    | cons b bs =>
      have hb : bs = [] := List.length_eq_zero_iff.mp (by simpa using hv)
      subst bs
      simp [Fintype.sum_option, feature, firstMoment, shortWord]
  | cons a as =>
    have ha : as = [] := List.length_eq_zero_iff.mp (by simpa using hu)
    subst as
    cases v with
    | nil => simp [Fintype.sum_option, feature, firstMoment, shortWord]
    | cons b bs =>
      have hb : bs = [] := List.length_eq_zero_iff.mp (by simpa using hv)
      subst bs
      simp only [List.reverse_singleton, List.cons_append, List.nil_append, firstMoment,
        Fintype.sum_option, feature, shortWord, Complex.star_def, Complex.conj_ofReal,
        mul_zero, zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      apply congrArg Complex.ofReal
      rw [Fintype.sum_prod_type]
      unfold pairMoment
      by_cases h : a.2 = b.2
      · have hterm (i : Fin n) :
            (∑ j : Fin 3, (if a.2 = j then simplexFeature a.1 i else 0) *
              (if b.2 = j then simplexFeature b.1 i else 0)) =
                simplexFeature a.1 i * simplexFeature b.1 i := by
          rw [← h, Finset.sum_eq_single a.2]
          · simp
          · intro j _ hj
            simp [Ne.symm hj]
          · simp
        simp_rw [hterm]
        rw [simplex_inner hn, ite_eq_left h]
      · rw [ite_eq_right h]
        symm
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : a.2 = j
        · simp [hj, show b.2 ≠ j from fun hb => h (hj.trans hb.symm)]
        · simp [hj]

theorem firstMoment_feasible {n : ℕ} (hn : 2 ≤ n) :
    Feasible 1 (firstMoment (n := n)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    cases w with
    | nil => simp [firstMoment]
    | cons a w =>
      cases w with
      | nil => simp [firstMoment]
      | cons b w =>
        have hz : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
        subst w
        simp [firstMoment, pairMoment_comm a b]
  · intro size words hwords c
    simp_rw [fun i j => firstMoment_gram hn (words i) (words j) (hwords i) (hwords j)]
    exact gram_nonnegative (fun i x => (feature (shortWord (words i)) x : ℂ)) c
  · intro l r h a
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst l r
    simp [firstMoment, pairMoment]
  · intro l r h i a b hab
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst l r
    simp [firstMoment, pairMoment, hab, Ne.symm hab]
  · intro l r h i j a b _
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst l r
    simp [firstMoment, pairMoment_comm (i, a) (j, b)]

end PauliHierarchy
