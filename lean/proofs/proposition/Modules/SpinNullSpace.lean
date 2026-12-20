import SpinCancellation

open scoped BigOperators Matrix

namespace PauliHierarchy

abbrev PauliOperator (n : ℕ) := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

def wordSpan (n k : ℕ) : Submodule ℂ (PauliOperator n) :=
  Submodule.span ℂ {A | ∃ w : Word n, w.length ≤ k ∧ A = matrixWord pauliGate w}

theorem pairingDensity_spin_span {n k : ℕ} (hk : k < n) {A : PauliOperator n}
    (hA : A ∈ wordSpan n k) (a : Fin 3) :
    densityFunctional (pairingDensity n) (A * spinForm a) = 0 := by
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨w, hw, rfl⟩ := h
    exact pairingDensity_spin_word w a (hw.trans_lt hk)
  | zero => simp
  | add A B _ _ hA hB => simp [add_mul, hA, hB]
  | smul c A _ hA => simp [Matrix.smul_mul, hA]

theorem wordSpan_adjoint {n k : ℕ} {A : PauliOperator n} (hA : A ∈ wordSpan n k) :
    Aᴴ ∈ wordSpan n k := by
  induction hA using Submodule.span_induction with
  | mem A h =>
    obtain ⟨w, hw, rfl⟩ := h
    apply Submodule.subset_span
    exact ⟨w.reverse, by simpa using hw, (matrixWord_reverse pauliGate pauliGate_adjoint w).symm⟩
  | zero => simpa using (wordSpan n k).zero_mem
  | add A B _ _ ha hb => simpa using (wordSpan n k).add_mem ha hb
  | smul c A _ ha => simpa using (wordSpan n k).smul_mem (star c) ha

theorem wordSpan_mul {n k l : ℕ} {A B : PauliOperator n}
    (hA : A ∈ wordSpan n k) (hB : B ∈ wordSpan n l) : A * B ∈ wordSpan n (k + l) := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨u, hu, rfl⟩ := hA
    induction hB using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨v, hv, rfl⟩ := hB
      apply Submodule.subset_span
      exact ⟨u ++ v, by simpa using Nat.add_le_add hu hv, (matrixWord_append pauliGate u v).symm⟩
    | zero => simpa using (wordSpan n (k + l)).zero_mem
    | add B C _ _ hb hc => simpa [mul_add] using (wordSpan n (k + l)).add_mem hb hc
    | smul c B _ hb => simpa [Matrix.mul_smul] using (wordSpan n (k + l)).smul_mem c hb
  | zero => simpa using (wordSpan n (k + l)).zero_mem
  | add A C _ _ ha hc => simpa [add_mul] using (wordSpan n (k + l)).add_mem ha hc
  | smul c A _ ha => simpa [Matrix.smul_mul] using (wordSpan n (k + l)).smul_mem c ha

theorem pairingDensity_spin_orthogonal {n k l : ℕ} (hk : k + l < n)
    {A B : PauliOperator n} (hA : A ∈ wordSpan n k) (hB : B ∈ wordSpan n l) (a : Fin 3) :
    densityFunctional (pairingDensity n) (Aᴴ * (B * spinForm a)) = 0 := by
  rw [← mul_assoc]
  exact pairingDensity_spin_span hk (wordSpan_mul (wordSpan_adjoint hA) hB) a

end PauliHierarchy
