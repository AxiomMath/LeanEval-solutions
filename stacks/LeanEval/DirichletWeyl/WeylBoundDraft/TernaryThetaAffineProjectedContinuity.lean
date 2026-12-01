module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedLifts

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedContinuity
open UpperHalfPlane
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
open TernaryThetaDomainPairing

lemma even (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (r : Residues (width N) (period N)) : Continuous (TernaryThetaAffineProjectedLifts.even N F r) := by
  simp_rw [show TernaryThetaAffineProjectedLifts.even N F r = fun τ => project N
    (fun s => TernaryThetaHalfComponentLift.even N (width N) (period N) F s τ) r from
      funext (TernaryThetaAffineProjectedLifts.even_components N F hF hd r)]
  change Continuous (fun τ => (Fintype.card (image N) : ℂ)⁻¹ *
    ∑ g : image N, TernaryThetaHalfComponentLift.even N (width N) (period N) F (g.val r) τ)
  exact continuous_const.mul (continuous_finsetSum _ (fun g _ =>
    TernaryThetaHalfComponentLift.continuous_even N (width N) (period N) F hF hd (g.val r)))

lemma odd (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (r : Residues (width N) (period N)) : Continuous (TernaryThetaAffineProjectedLifts.odd N F r) := by
  simp_rw [show TernaryThetaAffineProjectedLifts.odd N F r = fun τ => project N
    (fun s => TernaryThetaHalfComponentLift.odd N (width N) (period N) F s τ) r from
      funext (TernaryThetaAffineProjectedLifts.odd_components N F hF hd r)]
  change Continuous (fun τ => (Fintype.card (image N) : ℂ)⁻¹ *
    ∑ g : image N, TernaryThetaHalfComponentLift.odd N (width N) (period N) F (g.val r) τ)
  exact continuous_const.mul (continuous_finsetSum _ (fun g _ =>
    TernaryThetaHalfComponentLift.continuous_odd N (width N) (period N) F hF hd (g.val r)))

end DirichletWeylBound.TernaryThetaAffineProjectedContinuity
