module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspWeightedCompactGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspConstantSubtractedGram
open Classical Complex CompactQuotientL2 AllCuspLogPackets CompactSmoothL2Tests
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual full-index compact synthesis with its true constant projection removed. -/
def synthesis (g : SingularCusp χ→space) : DomainL2 q :=
  AllCuspCompactSynthesis.synthesis χ g-
    QuadraticConstantProjection.projection q (AllCuspCompactSynthesis.synthesis χ g)

/-- Exact constant Gram with actual quotient covolume and original pairing order. -/
def constantGram (g h : SingularCusp χ→space) : ℂ :=
  (inner ℂ (QuadraticConstantVector.oneVector q) (AllCuspCompactSynthesis.synthesis χ h)*
    conj (inner ℂ (QuadraticConstantVector.oneVector q) (AllCuspCompactSynthesis.synthesis χ g)))/
      (QuadraticConstantVector.covolume q:ℂ)

/-- The precise unresolved scalar correction, without assuming its cancellation. -/
def correction (g h : SingularCusp χ→space) : ℂ :=
  AllCuspBoundarySpectral.residue χ g h-constantGram χ g h

lemma orthogonal (g : SingularCusp χ→space) :
    inner ℂ (QuadraticConstantVector.oneVector q) (synthesis χ g)=0 :=
  NormalizedConstantProjection.orthogonal (QuadraticConstantVector.oneVector q)
    (QuadraticConstantVector.covolume_pos q) (QuadraticConstantVector.inner_self q) _

/-- Actual compact weighted Gram with the complete, explicit constant-residue correction retained. -/
lemma gram (g h : SingularCusp χ→space) :
    inner ℂ (synthesis χ g) (synthesis χ h)=
      (2*Real.pi)⁻¹ • AllCuspWeightedMatrix.form χ
        (fun i=>AllCuspWeightedCompactGram.weighted (g i))
        (fun i=>AllCuspWeightedCompactGram.weighted (h i))+correction χ g h := by
  unfold synthesis QuadraticConstantProjection.projection
  rw [NormalizedConstantProjection.gram (QuadraticConstantVector.oneVector q)
    (QuadraticConstantVector.covolume_pos q) (QuadraticConstantVector.inner_self q),
    AllCuspBoundarySpectral.synthesis_gram,AllCuspWeightedCompactGram.form_eq_integral]
  unfold correction constantGram
  ring

/-- The needed constant-subtracted compact identity is exactly cancellation of the displayed correction. -/
lemma gram_iff (g h : SingularCusp χ→space) :
    (inner ℂ (synthesis χ g) (synthesis χ h)=
      (2*Real.pi)⁻¹ • AllCuspWeightedMatrix.form χ
        (fun i=>AllCuspWeightedCompactGram.weighted (g i))
        (fun i=>AllCuspWeightedCompactGram.weighted (h i))) ↔
      AllCuspBoundarySpectral.residue χ g h=constantGram χ g h := by
  rw [gram,add_eq_left,correction,sub_eq_zero]

end DirichletWeylBound.AllCuspConstantSubtractedGram
