module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineCompactAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineVectorInverse
open UpperHalfPlane MeasureTheory CongruenceSubgroup
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant

/-- Literal full finite contraction on the unchanged hyperbolic target fundamental domain. -/
def even (N : ℕ) [NeZero N] (G : Residues (width N) (period N)→ℍ→ℂ) (z : ℍ) : ℂ :=
  ∫τ in ModularGroup.fdo, (AffineCompactAdjoint.evenWeight τ:ℂ)*
    ∑r,star (G r τ)*TernaryThetaAffineProjectedKernels.even N r z τ

/-- The odd inverse uses the original reciprocal-square-root Petersson weight. -/
def odd (N : ℕ) [NeZero N] (G : Residues (width N) (period N)→ℍ→ℂ) (z : ℍ) : ℂ :=
  ∫τ in ModularGroup.fdo, (AffineCompactAdjoint.oddWeight τ:ℂ)*
    ∑r,star (G r τ)*TernaryThetaAffineProjectedKernels.odd N r z τ

lemma even_integrable (N : ℕ) [NeZero N] (G : Residues (width N) (period N)→ℍ→ℂ) (z : ℍ)
    (hG : ∀r,IntegrableOn (fun τ=>(AffineCompactAdjoint.evenWeight τ:ℂ)*
      star (G r τ)*TernaryThetaAffineProjectedKernels.even N r z τ) ModularGroup.fdo) :
    IntegrableOn (fun τ=>(AffineCompactAdjoint.evenWeight τ:ℂ)*
      ∑r,star (G r τ)*TernaryThetaAffineProjectedKernels.even N r z τ) ModularGroup.fdo := by
  simp only [Finset.mul_sum,←mul_assoc]
  exact integrable_finsetSum _ (fun r _=>hG r)

lemma odd_integrable (N : ℕ) [NeZero N] (G : Residues (width N) (period N)→ℍ→ℂ) (z : ℍ)
    (hG : ∀r,IntegrableOn (fun τ=>(AffineCompactAdjoint.oddWeight τ:ℂ)*
      star (G r τ)*TernaryThetaAffineProjectedKernels.odd N r z τ) ModularGroup.fdo) :
    IntegrableOn (fun τ=>(AffineCompactAdjoint.oddWeight τ:ℂ)*
      ∑r,star (G r τ)*TernaryThetaAffineProjectedKernels.odd N r z τ) ModularGroup.fdo := by
  simp only [Finset.mul_sum,←mul_assoc]
  exact integrable_finsetSum _ (fun r _=>hG r)

lemma even_eq_sum (N : ℕ) [NeZero N] (G : Residues (width N) (period N)→ℍ→ℂ) (z : ℍ)
    (hG : ∀r,IntegrableOn (fun τ=>(AffineCompactAdjoint.evenWeight τ:ℂ)*
      star (G r τ)*TernaryThetaAffineProjectedKernels.even N r z τ) ModularGroup.fdo) :
    even N G z=∑r,∫τ in ModularGroup.fdo,(AffineCompactAdjoint.evenWeight τ:ℂ)*
      star (G r τ)*TernaryThetaAffineProjectedKernels.even N r z τ := by
  simp only [even,Finset.mul_sum,←mul_assoc]
  exact integral_finsetSum _ (fun r _=>hG r)

lemma odd_eq_sum (N : ℕ) [NeZero N] (G : Residues (width N) (period N)→ℍ→ℂ) (z : ℍ)
    (hG : ∀r,IntegrableOn (fun τ=>(AffineCompactAdjoint.oddWeight τ:ℂ)*
      star (G r τ)*TernaryThetaAffineProjectedKernels.odd N r z τ) ModularGroup.fdo) :
    odd N G z=∑r,∫τ in ModularGroup.fdo,(AffineCompactAdjoint.oddWeight τ:ℂ)*
      star (G r τ)*TernaryThetaAffineProjectedKernels.odd N r z τ := by
  simp only [odd,Finset.mul_sum,←mul_assoc]
  exact integral_finsetSum _ (fun r _=>hG r)

lemma even_invariant {N : ℕ} [NeZero N] (G : Residues (width N) (period N)→ℍ→ℂ)
    (g : Gamma0 N) (z : ℍ) : even N G (g.val • z)=even N G z := by
  simp only [even,TernaryThetaAffineProjectedKernels.even_invariant]

lemma odd_invariant {N : ℕ} [NeZero N] (G : Residues (width N) (period N)→ℍ→ℂ)
    (g : Gamma0 N) (z : ℍ) : odd N G (g.val • z)=odd N G z := by
  simp only [odd,TernaryThetaAffineProjectedKernels.odd_invariant]

end DirichletWeylBound.AffineVectorInverse
