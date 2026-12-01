module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteTotalMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidueOne
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidualBoundarySpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspNonquadraticResidue
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspComplexLogPackets CompactSmoothL2Tests
open AllCuspFiniteRowKernel AllCuspScatteringPole AllCuspBoundarySpectral AllCuspCompactSynthesis
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
include hχ

lemma projected_mass_zero (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    (∑ c : ZMod q,PeriodicRowLFunction.mass ⟨q,NeZero.pos q⟩
      (FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ) c)=0 :=
  FiniteRowTotalMass.projected_total_zero ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j)
    (AllCuspFiniteTotalMass.total_row_zero χ hχ i j) ψ

/-- The actual arithmetic pole-one regularization vanishes for nonquadratic nebentypus. -/
lemma completed_one_zero (i j : SingularCusp χ) : completed χ i j 1=0 := by
  rw [completed_one]
  simp only [projected_mass_zero χ hχ,zero_div,Finset.sum_const_zero,mul_zero]

/-- Every genuine compact-packet residue at one vanishes; no residual positivity is assumed. -/
lemma residue_zero (i j : SingularCusp χ) (g h : Test) :
    AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1=0 := by
  rw [AllCuspResidueOne.residue_eq,kernelCompleted,completed_one_zero χ hχ,mul_zero]

lemma total_residue_zero (g h : SingularCusp χ→space) : residue χ g h=0 := by
  simp only [residue,residue_zero χ hχ,Finset.sum_const_zero]

/-- The original nonquadratic full-index Gram is exactly the genuine boundary matrix integral. -/
lemma synthesis_gram (g h : SingularCusp χ→space) :
    inner ℂ (synthesis χ g) (synthesis χ h)=
      (2*Real.pi)⁻¹ • (∫ t,diagonal χ g h t+scattering χ g h t) := by
  rw [AllCuspBoundarySpectral.synthesis_gram,total_residue_zero χ hχ,add_zero]

/-- The actual residual Gram has no pole contribution, retaining the selected original Fricke term. -/
lemma residual_gram (g h : SingularCusp χ→space) :
    inner ℂ (residual χ hχ g) (residual χ hχ h)=
      (2*Real.pi)⁻¹ • (∫ t,diagonal χ g h t+scattering χ g h t)-
        (2*Real.pi)⁻¹ • ∫ t,inner ℂ
          (OriginalFrickeChannel.standardTransform χ hχ (synthesis χ g) t)
          (OriginalFrickeChannel.standardTransform χ hχ (synthesis χ h) t) := by
  rw [←AllCuspResidualBoundarySpectral.gram_eq_inner,AllCuspResidualBoundarySpectral.gram,
    total_residue_zero χ hχ,add_zero]

end DirichletWeylBound.AllCuspNonquadraticResidue
