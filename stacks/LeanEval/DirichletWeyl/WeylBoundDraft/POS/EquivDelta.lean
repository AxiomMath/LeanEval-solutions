module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.LaplacianCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.LaplacianAbstract
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.WeilInvariance

set_option maxSynthPendingDepth 3

/-!
# POS-EQUIV-Δ: `Mop` commutes with the Laplacian

Math: `Δ_z Θ_r = Δ_τ^{(1/2)} Θ_r` (kernel differential identities, `TernaryThetaCosetZDifferential`,
`TernaryThetaCosetTauDifferential`) + self-adjointness of `Δ^{(1/2)}` on the SL₂(ℤ)-invariant Weil vector
`(θ*f_r)_r` (integration by parts over `fdo`; the boundary terms cancel only for the *full vector*, which is why
this is stated for `Mop`, built from the vector kernel, and not for the frozen affine `Maff`).
References: Shintani 1975; Katok–Sarnak 1993 §2.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup
open EffectiveNebentypus AutomorphicLaplacian CompactQuotientL2

variable {q : ℕ} [NeZero q]

/-! `Mop_laplacian_eigen` (in `POS/Equiv/LaplacianCore.lean`) is the Δ-commutation used by the assembly:
for a cusp vector with a regular representative and `Δ f = lam f`, `Δ (Mop b f) = lam • Mop b f`. -/

end DirichletWeylBound.POS
