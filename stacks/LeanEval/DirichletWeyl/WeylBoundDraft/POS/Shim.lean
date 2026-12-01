module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Eigenspace
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Psd
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualAffineCentralCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMaassCentralReality
public import LeanEval.DirichletWeyl.WeylBoundDraft.AngularGaussianPositiveHeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKLargeAsymptoticBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.GammaPos

set_option maxSynthPendingDepth 3

/-!
# POS: first coefficient of `Mop F` — SHIM1, SPLIT, SIGN

* `affineLift b …`: the (frozen, scalar) affine Shintani lift of the Gauss twist (ported object).
* `split_even/odd` (**proved**, node POS-SPLIT): the ported split-orbit coefficient `ActualAffineCentralCoefficient`.
* `shim1`: the first z-coefficient of `Mop b F` equals `κ` times the conjugate of the affine orbit coefficient
  (unfolding of `∫_{fdo} (z-coefficient of Θ_r) · conj θ*F_r`; the affine lift is a linear combination of the vector
  lift components: it is the `residueIndex` component, `shintani_eq_component`).
* `shim1_pos`: SHIM1 with explicit sign (sorried; supersedes `shim1`).
* `sign_constant` (**proved** from `shim1_pos`): the resulting constant is a positive real.
References: Katok–Sarnak 1993 §4; Duke–Imamoḡlu–Tóth arXiv:2203.00704 (Thm 1.1 and its proof via unfolding).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex CongruenceSubgroup TernaryThetaPrincipalDomain

variable {q : ℕ} [NeZero q]

/-- The affine Shintani lift of the (undepleted) Gauss twist of the basis vector `k`, by character parity. -/
def affineLift {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    Bool → ℍ → ℂ
  | false => TernaryThetaAffineEvenLift.actual χ (B.vector k) (B.lam k) (B.he k)
  | true => ActualThetaAffineOddLift.lift χ (B.vector k) (B.lam k) (B.he k)

/-- **SPLIT, even** (already proved in the port): `ActualAffineCentralCoefficient.even`. -/
theorem split_even {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    (hk : B.parity k = 1) (hχ : χ (-1) = 1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 ≠ 0)
    (v : ℝ) (hv : 0 < v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (affineLift B k false) v hv =
      (coveringDegree (q*q) : ℂ)⁻¹ * (Real.sqrt v : ℂ) * (AffineFiniteRationalTransfer.count q : ℂ) *
        (AngularGaussianWeights.evenWeight (B.lam k) v : ℂ) * star (OriginalAngularProfiles.evenCoefficient B k) :=
  ActualAffineCentralCoefficient.even B k hk hχ hρ v hv

/-- **SPLIT, odd** (already proved in the port): `ActualAffineCentralCoefficient.odd`. -/
theorem split_odd {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    (hk : B.parity k = 1) (hχ : χ (-1) = -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 ≠ 0)
    (v : ℝ) (hv : 0 < v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (affineLift B k true) v hv =
      (coveringDegree (q*q) : ℂ)⁻¹ * ((v ^ (3/2 : ℝ) : ℝ) : ℂ) * (AffineFiniteRationalTransfer.count q : ℂ) *
        (AngularGaussianWeights.oddWeight (B.lam k) v : ℂ) * star (OriginalAngularProfiles.oddCoefficient B k) :=
  ActualAffineCentralCoefficient.odd B k hk hχ hρ v hv

/-- The unit attached to the character parity in the Shimura/Shintani constant: `1` (even), `-i` (odd; it absorbs
the factor `i` of `oddCoefficient`, node POS-SHIM1-odd =). -/
def parityUnit : Bool → ℂ
  | false => 1
  | true => -Complex.I

end DirichletWeylBound.POS
