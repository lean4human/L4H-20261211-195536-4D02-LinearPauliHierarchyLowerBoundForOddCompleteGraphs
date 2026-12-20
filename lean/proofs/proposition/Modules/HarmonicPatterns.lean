import CoordinateReplacement

open scoped BigOperators

namespace PauliHierarchy

noncomputable def patternSum {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    [DecidableEq V] (inside : Finset V) (pattern : Finset I) (f q : (I → V) → ℂ) : ℂ :=
  ∑ x : I → V, if ∀ j, x j ∈ inside ↔ j ∈ pattern then q x * f x else 0

theorem patternSum_insert_neg {I V : Type*} [Fintype I] [DecidableEq I]
    [Fintype V] [Nonempty V] [DecidableEq V] (inside : Finset V) (pattern : Finset I)
    (f q : (I → V) → ℂ) {i : I} (hi : i ∉ pattern)
    (harmonic : ∀ x, ∑ v : V, f (Function.update x i v) = 0)
    (fixed : ∀ x v, q (Function.update x i v) = q x) :
    patternSum inside pattern f q = -patternSum inside (insert i pattern) f q := by
  classical
  let rest (x : I → V) : Prop := ∀ j, j ≠ i → (x j ∈ inside ↔ j ∈ pattern)
  let w (x : I → V) : ℂ := if rest x then q x else 0
  have hw : ∀ x v, w (Function.update x i v) = w x := by
    intro x v
    have hrest : rest (Function.update x i v) ↔ rest x := by
      simp only [rest]
      exact forall_congr' fun j => imp_congr_right fun hj => by simp [Function.update_of_ne hj]
    simp [w, hrest, fixed]
  have h := coordinate_complement i f w inside harmonic hw
  have hout (x : I → V) : (∀ j, x j ∈ inside ↔ j ∈ pattern) ↔
      x i ∉ inside ∧ rest x := by
    constructor
    · intro hx
      exact ⟨fun xin => hi ((hx i).mp xin), fun j _ => hx j⟩
    · rintro ⟨hx, hr⟩ j
      by_cases hj : j = i
      · subst j
        simp [hx, hi]
      · exact hr j hj
  have hin (x : I → V) : (∀ j, x j ∈ inside ↔ j ∈ insert i pattern) ↔
      x i ∈ inside ∧ rest x := by
    constructor
    · intro hx
      refine ⟨(hx i).mpr (Finset.mem_insert_self _ _), ?_⟩
      intro j hj
      simpa [hj] using hx j
    · rintro ⟨hx, hr⟩ j
      by_cases hj : j = i
      · subst j
        simp [hx]
      · simpa [hj] using hr j hj
  have hleft (x : I → V) :
      (if x i ∈ inside then 0 else w x * f x) =
        (if ∀ j, x j ∈ inside ↔ j ∈ pattern then q x * f x else 0) := by
    by_cases ha : x i ∈ inside <;> by_cases hb : rest x <;> simp [hout, ha, hb, w]
  have hright (x : I → V) :
      (if x i ∈ inside then w x * f x else 0) =
        (if ∀ j, x j ∈ inside ↔ j ∈ insert i pattern then q x * f x else 0) := by
    simp only [hin]
    by_cases ha : x i ∈ inside <;> by_cases hb : rest x <;> simp [ha, hb, w]
  simpa only [hleft, hright, patternSum] using h

theorem patternSum_complete {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    [Nonempty V] [DecidableEq V] (inside : Finset V) (pattern : Finset I)
    (f q : (I → V) → ℂ)
    (harmonic : ∀ i, ∀ x, ∑ v : V, f (Function.update x i v) = 0)
    (fixed : ∀ i ∉ pattern, ∀ x v, q (Function.update x i v) = q x) :
    patternSum inside pattern f q = (-1 : ℂ) ^ patternᶜ.card *
      patternSum inside Finset.univ f q := by
  classical
  induction hsize : patternᶜ.card using Nat.strong_induction_on generalizing pattern with
  | h size ih =>
    by_cases hfull : pattern = Finset.univ
    · have hzero : size = 0 := by simpa [hfull] using hsize.symm
      simp [hfull, hzero]
    · have hx : ∃ i, i ∉ pattern := by
        by_contra! he
        apply hfull
        ext j
        simp [he j]
      obtain ⟨i, hnot⟩ := hx
      have hi : i ∈ patternᶜ := Finset.mem_compl.mpr hnot
      have hstep : (insert i pattern)ᶜ = patternᶜ.erase i := by
        ext j
        simp [eq_comm]
      have hcard : (insert i pattern)ᶜ.card + 1 = patternᶜ.card := by
        rw [hstep, Finset.card_erase_add_one hi]
      have hlt : (insert i pattern)ᶜ.card < size := by omega
      have hfixed : ∀ j ∉ insert i pattern, ∀ x v, q (Function.update x j v) = q x :=
        fun j hj => fixed j (fun hp => hj (Finset.mem_insert_of_mem hp))
      rw [patternSum_insert_neg inside pattern f q hnot (harmonic i) (fixed i hnot),
        ih _ hlt (insert i pattern) hfixed rfl, ← hsize, ← hcard, pow_succ]
      ring

theorem patternSum_zero_of_small_support {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]
    [Nonempty V] [DecidableEq V] (inside : Finset V) (pattern : Finset I)
    (f q : (I → V) → ℂ)
    (harmonic : ∀ i, ∀ x, ∑ v : V, f (Function.update x i v) = 0)
    (fixed : ∀ i ∉ pattern, ∀ x v, q (Function.update x i v) = q x)
    (injective_only : ∀ x, ¬ Function.Injective x → f x = 0)
    (small : inside.card < Fintype.card I) : patternSum inside pattern f q = 0 := by
  rw [patternSum_complete inside pattern f q harmonic fixed]
  suffices hz : patternSum inside Finset.univ f q = 0 by rw [hz, mul_zero]
  unfold patternSum
  apply Finset.sum_eq_zero
  intro x _
  by_cases h : ∀ i, x i ∈ inside
  · have hxi : ¬ Function.Injective x := by
      intro hx
      let g (i : I) : inside := ⟨x i, h i⟩
      have hi := Fintype.card_le_of_injective g (fun i j e => hx (congrArg Subtype.val e))
      rw [Fintype.card_coe] at hi
      omega
    simp [h, injective_only x hxi]
  · simp [h]

end PauliHierarchy
