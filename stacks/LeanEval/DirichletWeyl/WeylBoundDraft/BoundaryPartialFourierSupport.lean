module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryPartialFourier
public import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryPartialFourierSupport

open Complex BoundaryPartialFourier

variable {q : ℕ} [NeZero q]

/-- Translation covariance supplies the exact phase relation in the partial horizontal DFT. -/
theorem phase (K : ZMod q → ZMod q → ℂ)
    (hU : ∀ c d b, K c (c*b+d)=K c d) (c k : ZMod q) :
    value q K c k = ZMod.stdAddChar (-(k*c)) * value q K c k := by
  have ht (d : ZMod q) : K c (d+c) = K c d := by
    simpa only [mul_one, add_comm] using hU c d 1
  have hs := (Equiv.sum_comp (Equiv.addRight c)
    (fun d : ZMod q => K c d * ZMod.stdAddChar (-(k*d)))).symm
  have hh : (∑ d : ZMod q, K c d * ZMod.stdAddChar (-(k*d))) =
      (∑ d : ZMod q, K c d * ZMod.stdAddChar (-(k*d))) * ZMod.stdAddChar (-(k*c)) := by
    calc
      _ = ∑ d : ZMod q, K c (d+c) * ZMod.stdAddChar (-(k*(d+c))) := hs
      _ = _ := by
        simp only [ht, mul_add, neg_add, ZMod.stdAddChar.map_add_eq_mul,
          ← mul_assoc, Finset.sum_mul]
  change (q : ℂ)⁻¹ * _ = _
  calc
    _ = (q : ℂ)⁻¹ * ((∑ d : ZMod q, K c d * ZMod.stdAddChar (-(k*d))) *
        ZMod.stdAddChar (-(k*c))) := congrArg (fun z : ℂ => (q : ℂ)⁻¹ * z) hh
    _ = _ := by unfold value; ring

/-- The original horizontal Fourier coefficient is supported on c*k=0 modulo q. -/
theorem eq_zero (K : ZMod q → ZMod q → ℂ)
    (hU : ∀ c d b, K c (c*b+d)=K c d) (c k : ZMod q) (hck : c*k ≠ 0) :
    value q K c k = 0 := by
  by_contra hv
  have he : ZMod.stdAddChar (-(k*c)) = (1 : ℂ) := by
    apply mul_right_cancel₀ hv
    simpa only [one_mul] using (phase K hU c k).symm
  have hz : -(k*c) = (0 : ZMod q) :=
    ZMod.injective_stdAddChar (he.trans ZMod.stdAddChar.map_zero_eq_one.symm)
  exact hck (by simpa only [neg_eq_zero, mul_comm] using hz)

end DirichletWeylBound.BoundaryPartialFourierSupport
