module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourTensorDensitySum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FourChannelCountingWeight
open Complex
variable {m b : ℕ} [NeZero m] [NeZero b]

omit [NeZero b] in
/-- The grouped four-stratum mass contributes precisely the original-q factor one/(4πb). -/
theorem value (h : (4:ℕ).Coprime m) (C : ℂ) :
    ((Nat.totient (4*m):ℝ)/(4*((b:ℝ)*(Nat.totient m:ℝ))))/(2*Real.pi)*‖C‖^2=
      ‖C‖^2/(4*Real.pi*b) := by
  rw [Nat.totient_mul h,show Nat.totient 4=2 by decide,Nat.cast_mul,Nat.cast_ofNat]
  have hφ : (Nat.totient m:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  field_simp

end DirichletWeylBound.FourChannelCountingWeight
