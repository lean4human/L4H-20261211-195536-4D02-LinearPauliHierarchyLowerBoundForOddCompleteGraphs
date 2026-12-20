import CommonAxisCancellation

open scoped symmDiff

namespace PauliHierarchy

theorem disjoint_toList_append_perm {n : ℕ} (s t : Finset (Fin n)) (h : Disjoint s t) :
    (s.toList ++ t.toList).Perm (s ∪ t).toList := by
  apply (List.perm_ext_iff_of_nodup _ (Finset.nodup_toList _)).2
  · intro i
    simp
  · rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro i his j hjt hij
    subst j
    exact Finset.disjoint_left.mp h (Finset.mem_toList.mp his) (Finset.mem_toList.mp hjt)

theorem axis_moment_support_pair {n : ℕ} {moment : Word n → ℂ}
    (feasible : Feasible n moment) (a : Fin 3) (s t : Finset (Fin n)) :
    moment (axisWord a (s.toList.reverse ++ t.toList)) = moment (axisWord a (s ∆ t).toList) := by
  let common := (s ∩ t).toList
  let left := (s \ t).toList
  let right := (t \ s).toList
  have hs : (common ++ left).Perm s.toList := by
    have hd : Disjoint (s ∩ t) (s \ t) := by
      refine Finset.disjoint_left.2 ?_
      intro i hi hdiff
      exact (Finset.mem_sdiff.mp hdiff).2 (Finset.mem_inter.mp hi).2
    have hu : (s ∩ t) ∪ (s \ t) = s := by
      ext i
      classical
      by_cases hit : i ∈ t <;> simp [hit]
    simpa only [hu] using disjoint_toList_append_perm (s ∩ t) (s \ t) hd
  have ht : (common ++ right).Perm t.toList := by
    have hd : Disjoint (s ∩ t) (t \ s) := by
      refine Finset.disjoint_left.2 ?_
      intro i hi hdiff
      exact (Finset.mem_sdiff.mp hdiff).2 (Finset.mem_inter.mp hi).1
    have hu : (s ∩ t) ∪ (t \ s) = t := by
      ext i
      classical
      by_cases his : i ∈ s <;> simp [his]
    simpa only [hu] using disjoint_toList_append_perm (s ∩ t) (t \ s) hd
  have hreverse := (List.reverse_perm (common ++ left)).trans
    (hs.trans (List.reverse_perm s.toList).symm)
  have hfirst := hreverse.append ht
  have hlen : (s.toList.reverse ++ t.toList).length ≤ 2 * n := by
    have hsCard : s.card ≤ n := by simpa using s.card_le_univ
    have htCard : t.card ≤ n := by simpa using t.card_le_univ
    simp only [List.length_append, List.length_reverse, Finset.length_toList]
    omega
  have hmiddle : 2 * common.length + (left ++ right).length ≤ 2 * n := by
    rw [← hfirst.length_eq] at hlen
    simp only [List.length_append, List.length_reverse] at hlen ⊢
    omega
  have hlast : (left.reverse ++ right).Perm (s ∆ t).toList := by
    have hd : Disjoint (s \ t) (t \ s) := by
      refine Finset.disjoint_left.2 ?_
      intro i hi hj
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
    have h := (List.reverse_perm left).append_right right
    exact h.trans (disjoint_toList_append_perm (s \ t) (t \ s) hd)
  calc
    _ = moment (axisWord a ((common ++ left).reverse ++ (common ++ right))) := by
      simpa using axis_moment_perm feasible a hfirst.symm [] [] (by simpa using hlen)
    _ = moment (axisWord a (left.reverse ++ right)) :=
      axis_moment_common_subset feasible a common left right hmiddle
    _ = _ := by
      have hshort : (left.reverse ++ right).length ≤ 2 * n := by
        simp only [List.length_append, List.length_reverse] at hmiddle ⊢
        omega
      simpa using axis_moment_perm feasible a hlast [] [] (by simpa using hshort)

end PauliHierarchy
