module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs

set_option maxSynthPendingDepth 3

/-!
# Polynomial heads in the complete-intersection argument

Polynomial-algebra preliminary for the complete-intersection density argument. A polynomial in
variables `β ⊕ α` is regarded as a polynomial in `β` with coefficients in `k[α]`; a nonzero `P`
has a nonzero "head" `R ∈ k[α]` such that every `x` with `R(x) ≠ 0` specialises `P` to a nonzero
polynomial `Q` in `β`.

## Main results
* `KLOS.Ji.CIA.eval_sumAlgEquiv` : evaluation of `P` on `Sum.elim y x` via `sumAlgEquiv`.
* `KLOS.Ji.CIA.exists_head` : the nonzero head `R` with `Q ≠ 0` and `eval y Q = eval (Sum.elim y x) P`.
-/

@[expose] public noncomputable section

namespace KLOS.Ji.CIA

open MvPolynomial

theorem eval_sumAlgEquiv {k : Type*} [Field k] {α β : Type*} (P : MvPolynomial (β ⊕ α) k)
    (x : α → k) (y : β → k) :
    eval (Sum.elim y x) P =
      eval y (MvPolynomial.map (eval x : MvPolynomial α k →+* k)
        (sumAlgEquiv k β α P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with i | i <;> simp [hp]

theorem exists_head {k : Type*} [Field k] {α β : Type*} (P : MvPolynomial (β ⊕ α) k) (hP : P ≠ 0) :
    ∃ R : MvPolynomial α k, R ≠ 0 ∧ ∀ x : α → k, eval x R ≠ 0 →
      ∃ Q : MvPolynomial β k, Q ≠ 0 ∧ ∀ y : β → k, eval y Q = eval (Sum.elim y x) P := by
  have h1 : sumAlgEquiv k β α P ≠ 0 := by simpa using hP
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 h1
  refine ⟨(sumAlgEquiv k β α P).coeff d, hd, fun x hx => ⟨_, ?_, fun y => (eval_sumAlgEquiv P x y).symm⟩⟩
  rw [MvPolynomial.ne_zero_iff]
  exact ⟨d, by rwa [MvPolynomial.coeff_map]⟩

end KLOS.Ji.CIA
end
