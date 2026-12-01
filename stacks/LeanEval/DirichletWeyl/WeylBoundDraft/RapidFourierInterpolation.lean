module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.RapidFourierInterpolation

/-- Arbitrarily small zeroth-order Fourier size offsets a fixed polynomial high-jet loss.
The conclusion follows by multiplying the two genuine estimates and taking a square root. -/
lemma bound {Q W f C M K : ℝ} (hQ : 0<Q) (_hW : 0≤W) (hf : 0≤f) (hC : 0≤C)
    (hsmall : f≤C*Q^(-(2*M+K))) (hlarge : W^2*f≤C*Q^K) :
    W*f≤C*Q^(-M) := by
  have hp : Q^(-(2*M+K))*Q^K=(Q^(-M))^2 := by
    rw [←Real.rpow_add hQ,←Real.rpow_natCast,←Real.rpow_mul hQ.le]
    congr 1
    ring
  have h := mul_le_mul hsmall hlarge (by positivity : 0≤W^2*f) (by positivity : 0≤C*Q^(-(2*M+K)))
  have hsq : (W*f)^2≤(C*Q^(-M))^2 := by
    calc
      _ = f*(W^2*f) := by ring
      _ ≤ (C*Q^(-(2*M+K)))*(C*Q^K) := h
      _ = C^2*(Q^(-(2*M+K))*Q^K) := by ring
      _ = _ := by rw [hp];ring
  have hr : 0≤C*Q^(-M) := by positivity
  nlinarith

/-- A radial estimate of order 2N and a stronger zeroth estimate yield rapid radial decay N. -/
lemma radial_bound {Q t f C M K : ℝ} (hQ : 0<Q) (ht : 0≤t) (hf : 0≤f) (hC : 0≤C)
    (N : ℕ) (hsmall : f≤C*Q^(-(2*M+K)))
    (hlarge : (1+t)^(2*N)*f≤C*Q^K) :
    (1+t)^N*f≤C*Q^(-M) := by
  apply bound hQ (by positivity) hf hC hsmall
  simpa only [←pow_mul,Nat.mul_comm] using hlarge

end DirichletWeylBound.RapidFourierInterpolation
