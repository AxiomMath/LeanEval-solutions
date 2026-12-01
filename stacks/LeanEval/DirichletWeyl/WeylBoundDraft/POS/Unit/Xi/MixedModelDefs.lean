module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Shim1Base

set_option maxSynthPendingDepth 3

/-!
# Mixed model: definitions of the Poisson classes (`classTerm`, `classKernel`, `Pcl`)

Split out of `MixedModel.lean` so that the class `S`-law (`MixedModelS.lean`) can be proved before the assembly.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open scoped Classical MatrixGroups Matrix

/-! ### Classes of Poisson terms -/

/-- The `a`-th term of the class `v = (2C, −m)` of the Poisson-transformed kernel of the residue `r`:
the term `kernelPoissonTerm r z τ a c m` with `r₂ + 4Nc = v 0`, `m = −v 1` (zero if `4N ∤ v 0 − r₂`). -/
def classTerm (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) (a : ℤ) : ℂ :=
  if (4 * (N : ℤ)) ∣ v 0 - (r.2.2.val : ℤ) then
    kernelPoissonTerm N r z τ a ((v 0 - (r.2.2.val : ℤ)) / (4 * N)) (-(v 1))
  else 0

/-- The class-`v` part of the (unprojected) theta kernel: `(Im z / 2) Σ_a classTerm`. -/
def classKernel (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) (v : Fin 2 → ℤ) : ℂ :=
  ((z.im / 2 : ℝ) : ℂ) * ∑' a : ℤ, classTerm N r z τ v a

/-- The class-`v` part of `pairingCoeff`: `evenWeight τ · Σ_r conj(G_r τ) · coeff_x(classKernel r (x+iy) τ v) 1`. -/
def Pcl (N : ℕ) [NeZero N] (G : Residues (width N) (period N) → ℍ → ℂ) (y : ℝ) (v : Fin 2 → ℤ) (τ : ℍ) : ℂ :=
  (AffineCompactAdjoint.evenWeight τ : ℂ) * ∑ r, star (G r τ) *
    UnitIntervalFourier.coeff
      (fun x => classKernel N r (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)) τ v) 1

end DirichletWeylBound.POS.Unit.Xi
