import AxisParity

namespace PauliHierarchy

theorem axis_moment_reverse_append {n level : ℕ} {moment : Word n → ℂ}
    (feasible : Feasible level moment) (a : Fin 3) (sites right : List (Fin n))
    (hlen : 2 * sites.length + right.length ≤ 2 * level) :
    moment (axisWord a (sites.reverse ++ sites ++ right)) = moment (axisWord a right) := by
  induction sites with
  | nil => rfl
  | cons i sites ih =>
    have hsize : sites.reverse.length + 2 + (sites ++ right).length ≤ 2 * level := by
      simp only [List.length_reverse, List.length_append, List.length_cons] at hlen ⊢
      omega
    have hcancel := axis_moment_cancel feasible a i sites.reverse (sites ++ right) hsize
    have hsmall : 2 * sites.length + right.length ≤ 2 * level := by
      simp only [List.length_cons] at hlen
      omega
    rw [List.reverse_cons]
    calc
      _ = moment (axisWord a (sites.reverse ++ (sites ++ right))) := by
        simpa only [List.append_assoc, List.singleton_append, List.cons_append,
          List.nil_append] using hcancel
      _ = _ := by simpa only [List.append_assoc] using ih hsmall

theorem axis_moment_common_subset {n level : ℕ} {moment : Word n → ℂ}
    (feasible : Feasible level moment) (a : Fin 3) (common left right : List (Fin n))
    (hlen : 2 * common.length + (left ++ right).length ≤ 2 * level) :
    moment (axisWord a ((common ++ left).reverse ++ (common ++ right))) =
      moment (axisWord a (left.reverse ++ right)) := by
  have hsize : (left.reverse ++ (common.reverse ++ common) ++ right).length ≤ 2 * level := by
    simp only [List.length_reverse, List.length_append] at hlen ⊢
    omega
  have hperm := axis_moment_perm feasible a
    (List.perm_append_comm (l₁ := left.reverse) (l₂ := common.reverse ++ common)) [] right
    (by simpa only [List.nil_append, List.append_assoc] using hsize)
  have hcancel := axis_moment_reverse_append feasible a common (left.reverse ++ right)
    (by simpa only [List.length_reverse, List.length_append] using hlen)
  rw [List.reverse_append]
  calc
    _ = moment (axisWord a ((common.reverse ++ common) ++ (left.reverse ++ right))) := by
      simpa only [List.append_assoc, List.nil_append] using hperm
    _ = _ := by simpa only [List.append_assoc] using hcancel

end PauliHierarchy
