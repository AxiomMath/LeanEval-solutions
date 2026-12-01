module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.CutoutAlgDefs
public import Mathlib.RingTheory.Nullstellensatz

set_option maxSynthPendingDepth 3

/-!
# Reduction of the cut-out theorem to a `K`-point

If `Q` is a prime of `K[x]` (`K` algebraically closed) and `f ∉ Q`, there is a `K`-point `a` on
`V(Q)` with `f(a) ≠ 0`.  Hence a form `F` with `F(a) ≠ 0` is not in `Q`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Chow.N1.Calc.Emb

variable {K : Type u} [Field K] [IsAlgClosed K] {m : ℕ}

/-- Nullstellensatz: a point of `V(Q)` where `f ∉ Q` does not vanish. -/
theorem exists_point_of_not_mem (Q : Ideal (Poly m K)) (hQ : Q.IsPrime) (f : Poly m K)
    (hf : f ∉ Q) : ∃ a : Fin (m + 1) → K, (∀ g ∈ Q, MvPolynomial.eval a g = 0) ∧
      MvPolynomial.eval a f ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : f ∈ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K Q) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    exact hcon x fun g hg => (MvPolynomial.mem_zeroLocus_iff.1 hx) g hg
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hQ.radical] at this
  exact hf this

end KLOS.Chow.N1.Calc.Emb

end
