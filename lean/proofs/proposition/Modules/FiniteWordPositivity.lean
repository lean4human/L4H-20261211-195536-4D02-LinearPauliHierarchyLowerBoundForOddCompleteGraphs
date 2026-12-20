import PauliModel

open scoped BigOperators ComplexConjugate

namespace PauliHierarchy

theorem feasible_psd_fintype {n level : ℕ} {moment : Word n → ℂ}
    (feasible : Feasible level moment) {ι : Type*} [Fintype ι]
    (words : ι → Word n) (short : ∀ i, (words i).length ≤ level) (coeff : ι → ℂ) :
    0 ≤ Complex.re (∑ i, ∑ j, star (coeff i) *
      moment ((words i).reverse ++ words j) * coeff j) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let entry (i j : ι) := star (coeff i) * moment ((words i).reverse ++ words j) * coeff j
  have h := feasible.2.2.1 (Fintype.card ι) (words ∘ e)
    (fun i => short (e i)) (coeff ∘ e)
  change 0 ≤ Complex.re (∑ i, ∑ j, entry (e i) (e j)) at h
  change 0 ≤ Complex.re (∑ i, ∑ j, entry i j)
  simp_rw [e.sum_comp] at h
  simpa only [e.sum_comp (fun i => ∑ j, entry i j)] using h

end PauliHierarchy
