module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineComponents
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedWeilWeights
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineWeil
open UpperHalfPlane TernaryThetaAffineCoordinates TernaryThetaAffineIndex
open TernaryThetaSelectedDilation TernaryThetaRectangularDiscriminant
open TernaryThetaRectangularCosetArithmetic TernaryThetaRectangularVectorPhase
open TernaryThetaFourierInversion

/-- The exact affine offset contributes one additive phase, independent of the character. -/
lemma index_phase (N : ℕ) [NeZero N] (s : Residues (width N) (period N)) :
    sPhase (width N) (period N) (residueIndex N) s=
      ZMod.stdAddChar (representative (width N) (period N) s 0:ZMod (width N)) := by
  rw [residueIndex,TernaryThetaRamifiedWeilWeights.index_phase,mul_one]

lemma residue_card (N : ℕ) [NeZero N] :
    Fintype.card (Residues (width N) (period N))=128*N^4 := by
  change Fintype.card (ZMod (2*(width N)^2) × (ZMod (period N) × ZMod (period N)))=_
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card,ZMod.card]
  unfold width period
  ring

lemma covolume (N : ℕ) [NeZero N] :
    ZLattice.covolume (TernaryThetaRectangularLattice.lattice (width N) (period N))=
      8*(N:ℝ)^2 := by
  rw [TernaryThetaRectangularLattice.covolume]
  simp only [width,period,Nat.cast_mul,Nat.cast_ofNat]
  ring

variable {q : ℕ} [NeZero q]

/-- Full odd S law with the exact principal-root factor and every refined residue retained. -/
lemma odd_S (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaAffineOddFinite.normalized χ z (inverted τ)=
      TernaryThetaRectangularVectorPoisson.normalizedSFactor (width (q*q)) (period (q*q)) τ*
        ∑s : Residues (width (q*q)) (period (q*q)),
          ZMod.stdAddChar (representative (width (q*q)) (period (q*q)) s 0:ZMod (width (q*q)))*
          TernaryThetaRectangularVectorKernel.normalized (width (q*q)) (period (q*q)) s (halfSource z) τ := by
  rw [TernaryThetaAffineComponents.odd_normalized,TernaryThetaRectangularVectorPoisson.normalized_S]
  simp_rw [index_phase]

/-- Full even S law, using the even factor with no odd polynomial denominator. -/
lemma even_S (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaAffineEvenFinite.normalized χ z (inverted τ)=
      TernaryThetaRectangularEvenPoisson.normalizedSFactor (width (q*q)) (period (q*q)) τ*
        ∑s : Residues (width (q*q)) (period (q*q)),
          ZMod.stdAddChar (representative (width (q*q)) (period (q*q)) s 0:ZMod (width (q*q)))*
          TernaryThetaRectangularEvenKernel.normalized (width (q*q)) (period (q*q)) s (halfSource z) τ := by
  rw [TernaryThetaAffineComponents.even_normalized,TernaryThetaRectangularEvenPoisson.normalized_S]
  simp_rw [index_phase]

end DirichletWeylBound.TernaryThetaAffineWeil
