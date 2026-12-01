module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedVectorComponents
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularVectorMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwist

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedWeilWeights
open UpperHalfPlane Complex TernaryThetaRectangularDiscriminant TernaryThetaRectangularCosetArithmetic
open TernaryThetaRectangularVectorKernel TernaryThetaRectangularVectorPhase
open TernaryThetaRamifiedVectorComponents TernaryThetaCosetTranslation TernaryThetaFourierInversion
variable {q : ℕ} [NeZero q]

lemma index_phase (N : ℕ) [NeZero N] (r : ZMod q) (s : Residues q N) :
    sPhase q N (index N r) s=ZMod.stdAddChar ((representative q N s 0:ZMod q)*r) := by
  rw [sPhase,parameter_index,realParameter_formula]
  have hp : TernaryThetaPolar.polar ![(r.val:ℝ),0,0]
      ![(representative q N s 0:ℝ)/(2*(q:ℝ)),(representative q N s 1:ℝ)/(N:ℝ),
        (representative q N s 2:ℝ)]=(r.val:ℝ)*(representative q N s 0:ℝ)/(q:ℝ) := by
    simp [TernaryThetaPolar.polar]
    ring
  rw [hp]
  have hz : ((representative q N s 0*(r.val:ℤ):ℤ):ZMod q)=
      (representative q N s 0:ZMod q)*r := by
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [←hz,ZMod.stdAddChar_coe]
  unfold e
  push_cast
  congr 1
  ring

/-- Exact transformed finite weight of the original ramified character vector. -/
def coefficient (χ : DirichletCharacter ℂ q) (N : ℕ) (s : Residues q N) : ℂ :=
  ∑r : ZMod q,χ r*sPhase q N (index N r) s

lemma coefficient_evaluation (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (N : ℕ) [NeZero N] (s : Residues q N) :
    coefficient χ N s=χ⁻¹ (representative q N s 0:ZMod q)*GaussTwist.tau χ := by
  simp only [coefficient,index_phase]
  simpa only [gaussSum,AddChar.mulShift_apply,GaussTwist.tau] using
    gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (representative q N s 0:ZMod q)

/-- The literal original χ kernel's target S law inside the complete finite Weil component space. -/
lemma original_normalized_S (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (z τ : ℍ) :
    TernaryThetaRamifiedOddFinite.normalized χ z (inverted τ)=
      TernaryThetaRectangularVectorPoisson.normalizedSFactor q (q*q) τ*GaussTwist.tau χ*
        ∑s : Residues q (q*q),χ⁻¹ (representative q (q*q) s 0:ZMod q)*normalized q (q*q) s z τ := by
  rw [normalized_components]
  simp_rw [TernaryThetaRectangularVectorPoisson.normalized_S]
  have h := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun (r : ZMod q) (s : Residues q (q*q))=>χ r*sPhase q (q*q) (index (q*q) r) s*
      normalized q (q*q) s z τ)
  calc
    _=TernaryThetaRectangularVectorPoisson.normalizedSFactor q (q*q) τ*
        ∑r : ZMod q,∑s : Residues q (q*q),χ r*sPhase q (q*q) (index (q*q) r) s*
          normalized q (q*q) s z τ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _=TernaryThetaRectangularVectorPoisson.normalizedSFactor q (q*q) τ*
        ∑s : Residues q (q*q),coefficient χ (q*q) s*normalized q (q*q) s z τ := by
      rw [h]
      simp only [coefficient,Finset.sum_mul]
    _=_ := by
      simp_rw [coefficient_evaluation χ hχ]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

end DirichletWeylBound.TernaryThetaRamifiedWeilWeights
