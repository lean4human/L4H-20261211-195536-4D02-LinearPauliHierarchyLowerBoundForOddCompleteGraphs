import PauliModel

open scoped BigOperators ComplexConjugate

namespace PauliHierarchy

noncomputable def upperTriangle {n : ℕ} (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then f i j else 0

theorem sum_symmetric {n : ℕ} (f : Fin n → Fin n → ℝ)
    (symmetric : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2 * upperTriangle f + ∑ i, f i i := by
  have split (i j : Fin n) : f i j =
      ((if i < j then f i j else 0) + (if j < i then f j i else 0)) +
        (if i = j then f i i else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · simp
    · simp [h, h.ne', not_lt_of_ge h.le, symmetric i j]
  let g (i j : Fin n) : ℝ := if i < j then f i j else 0
  let d (i j : Fin n) : ℝ := if i = j then f i i else 0
  calc
    _ = ∑ i, ∑ j, (g i j + g j i + d i j) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => split i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [show (∑ i, ∑ j, g j i) = ∑ i, ∑ j, g i j from Finset.sum_comm]
      simp [d, g, upperTriangle, two_mul]

theorem triangle_count (n : ℕ) :
    upperTriangle (fun _ _ : Fin n => 1) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h := sum_symmetric (fun _ _ : Fin n => (1 : ℝ)) (fun _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  linarith

theorem objective_eq_triangle {n : ℕ} (moment : Word n → ℂ) :
    objective moment =
      ((n : ℝ) * ((n : ℝ) - 1) / 2 -
        ∑ a : Fin 3, upperTriangle (fun i j => (moment [(i,a), (j,a)]).re)) / 4 := by
  have h (i j : Fin n) :
      (if i < j then (1 - ∑ a : Fin 3, (moment [(i,a), (j,a)]).re) / 4 else 0) =
      ((if i < j then 1 else 0) -
        ∑ a : Fin 3, if i < j then (moment [(i,a), (j,a)]).re else 0) / 4 := by
    split <;> simp [*]
  unfold objective
  simp_rw [h, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [show (∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ℝ) else 0) =
    (n : ℝ) * ((n : ℝ) - 1) / 2 from triangle_count n]
  congr 2
  let g (i j : Fin n) (a : Fin 3) : ℝ :=
    if i < j then (moment [(i,a), (j,a)]).re else 0
  change (∑ i, ∑ j, ∑ a, g i j a) = (∑ a, ∑ i, ∑ j, g i j a)
  calc
    _ = ∑ i, ∑ a, ∑ j, g i j a :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem objective_level_one_le {n : ℕ} {m : Word n → ℂ} (hm : Feasible 1 m) :
    objective m ≤ (n : ℝ) * ((n : ℝ) + 2) / 8 := by
  rcases hm with ⟨h0, _, hp, hsq, _, hcomm⟩
  have haxis (a : Fin 3) : -(n : ℝ) / 2 ≤ upperTriangle (fun i j => (m [(i,a),(j,a)]).re) := by
    have hpsd := hp n (fun i => [(i,a)]) (by simp) (fun _ => 1)
    have hpos : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (m [(i,a),(j,a)]).re := by
      simpa only [star_one, one_mul, mul_one, List.reverse_singleton, List.cons_append,
        List.nil_append, Complex.re_sum] using hpsd
    have hdiag (i : Fin n) : (m [(i,a),(i,a)]).re = 1 := by
      have h := hsq [] [] (by simp) (i,a)
      simpa [h0] using congrArg Complex.re h
    have hsym (i j : Fin n) : (m [(i,a),(j,a)]).re = (m [(j,a),(i,a)]).re := by
      by_cases hij : i = j
      · subst j
        rfl
      · have h := hcomm [] [] (by simp) i j a a hij
        simpa using congrArg Complex.re h
    rw [sum_symmetric _ hsym] at hpos
    simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hpos
    linarith
  have hs : (3 : ℝ) * (-(n : ℝ) / 2) ≤
      ∑ a : Fin 3, upperTriangle (fun i j => (m [(i,a),(j,a)]).re) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => haxis a)
  rw [objective_eq_triangle]
  nlinarith

end PauliHierarchy
