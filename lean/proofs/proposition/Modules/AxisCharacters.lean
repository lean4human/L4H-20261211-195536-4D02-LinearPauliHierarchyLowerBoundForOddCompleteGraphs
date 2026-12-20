import AxisDistribution

open scoped BigOperators symmDiff

namespace PauliHierarchy

noncomputable def axisCharacter {n : ℕ} (s : Fin n → Bool) (support : Finset (Fin n)) : ℝ :=
  ∏ i ∈ support, realAxisSign (s i)

theorem realAxisSign_mul_self (s : Bool) : realAxisSign s * realAxisSign s = 1 := by
  cases s <;> norm_num [realAxisSign, signedAxis]

theorem realAxisSign_not (s : Bool) : realAxisSign (!s) = - realAxisSign s := by
  cases s <;> norm_num [realAxisSign, signedAxis]

theorem axisCharacter_mul_self {n : ℕ} (s : Fin n → Bool) (support : Finset (Fin n)) :
    axisCharacter s support * axisCharacter s support = 1 := by
  rw [axisCharacter, ← Finset.prod_mul_distrib]
  simp only [realAxisSign_mul_self, Finset.prod_const_one]

theorem axisCharacter_symmDiff {n : ℕ} (signs : Fin n → Bool) (s t : Finset (Fin n)) :
    axisCharacter signs (s ∆ t) = axisCharacter signs s * axisCharacter signs t := by
  have hu : Disjoint (s \ t) (t \ s) := by
    refine Finset.disjoint_left.2 ?_
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hprod (a b : Finset (Fin n)) (h : a ⊆ b) :
      axisCharacter signs (b \ a) * axisCharacter signs a = axisCharacter signs b :=
    Finset.prod_sdiff h
  have hs : s \ (s ∩ t) = s \ t := by ext i; simp
  have ht : t \ (s ∩ t) = t \ s := by ext i; simp
  have hleft := hprod (s ∩ t) s Finset.inter_subset_left
  have hright := hprod (s ∩ t) t Finset.inter_subset_right
  rw [hs] at hleft
  rw [ht] at hright
  have hsplit : axisCharacter signs (s ∆ t) =
      axisCharacter signs (s \ t) * axisCharacter signs (t \ s) := by
    rw [Finset.symmDiff_def]
    exact Finset.prod_union hu
  rw [hsplit, ← hleft, ← hright]
  calc
    _ = axisCharacter signs (s \ t) * axisCharacter signs (t \ s) *
        (axisCharacter signs (s ∩ t) * axisCharacter signs (s ∩ t)) := by
      rw [axisCharacter_mul_self, mul_one]
    _ = _ := by ring

def flipAxisSign {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun signs := Function.update signs i (!signs i)
  invFun signs := Function.update signs i (!signs i)
  left_inv signs := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  right_inv signs := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]

theorem axisCharacter_flip {n : ℕ} (signs : Fin n → Bool) (s : Finset (Fin n))
    {i : Fin n} (hi : i ∈ s) : axisCharacter (flipAxisSign i signs) s = - axisCharacter signs s := by
  unfold axisCharacter
  rw [← Finset.mul_prod_erase s (fun j => realAxisSign ((flipAxisSign i signs) j)) hi,
    ← Finset.mul_prod_erase s (fun j => realAxisSign (signs j)) hi]
  have hiFlip : flipAxisSign i signs i = !signs i := by simp [flipAxisSign]
  rw [hiFlip, realAxisSign_not, neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  simp [flipAxisSign, Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem axisCharacter_sum {n : ℕ} (s : Finset (Fin n)) :
    (∑ signs : Fin n → Bool, axisCharacter signs s) = if s = ∅ then (2 : ℝ) ^ n else 0 := by
  classical
  by_cases hs : s = ∅
  · subst s
    simp [axisCharacter]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have h := (flipAxisSign i).sum_comp (fun signs => axisCharacter signs s)
    simp only [axisCharacter_flip _ _ hi, Finset.sum_neg_distrib] at h
    have hzero : (∑ signs : Fin n → Bool, axisCharacter signs s) = 0 := by linarith
    simp [hs, hzero]

end PauliHierarchy
