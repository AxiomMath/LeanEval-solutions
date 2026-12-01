module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundarySpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspResidualBoundarySpectral
open Classical Complex MeasureTheory CompactSmoothL2Tests AllCuspLogPackets AllCuspCompactSynthesis
open AllCuspBoundarySpectral CompactQuotientL2
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

lemma cuspProjection_synthesis (g : SingularCusp χ→space) :
    OriginalResidualProjection.cuspProjection χ (synthesis χ g)=0 := by
  change OriginalResidualProjection.cuspProjection χ (∑ i,packetLinear χ i (g i))=0
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i _=>AllCuspResidualGram.cuspProjection_packet χ i (test (g i)))

lemma projection_synthesis (g : SingularCusp χ→space) :
    OriginalResidualProjection.projection χ hχ (synthesis χ g)=
      synthesis χ g-OriginalFrickeChannel.projection χ hχ (synthesis χ g) := by
  change synthesis χ g-OriginalResidualProjection.cuspProjection χ (synthesis χ g)-_= _
  rw [cuspProjection_synthesis,sub_zero]
  rfl

/-- Exact original selected-channel subtraction for the full-index compact wave. -/
lemma residual_inner (g h : SingularCusp χ→space) :
    inner ℂ (residual χ hχ g) (residual χ hχ h)=
      inner ℂ (synthesis χ g) (synthesis χ h)-
        inner ℂ (OriginalFrickeChannel.projection χ hχ (synthesis χ g))
          (OriginalFrickeChannel.projection χ hχ (synthesis χ h)) := by
  change inner ℂ (OriginalResidualProjection.projection χ hχ (synthesis χ g))
    (OriginalResidualProjection.projection χ hχ (synthesis χ h))=_
  have he := (OriginalResidualProjection.symmetric χ hχ (synthesis χ g)
    (OriginalResidualProjection.projection χ hχ (synthesis χ h))).trans
    (congrArg (fun v=>inner ℂ (synthesis χ g) v)
      (OriginalResidualProjection.idempotent χ hχ (synthesis χ h)))
  apply he.trans
  rw [projection_synthesis,inner_sub_right]
  congr 1
  exact ((IsometricChannelProjection.inner_projected (OriginalFrickeChannel.channel χ hχ) _ _).trans
    (IsometricChannelProjection.inner_projection (OriginalFrickeChannel.channel χ hχ) _ _).symm).symm

/-- The actual residual boundary expression retains both the pole and the literal Fricke transform. -/
def gram (g h : SingularCusp χ→space) : ℂ :=
  ((2*Real.pi)⁻¹ • (∫ t,diagonal χ g h t+scattering χ g h t)+residue χ g h)-
    (2*Real.pi)⁻¹ • ∫ t,inner ℂ
      (OriginalFrickeChannel.standardTransform χ hχ (synthesis χ g) t)
      (OriginalFrickeChannel.standardTransform χ hχ (synthesis χ h) t)

lemma gram_eq_inner (g h : SingularCusp χ→space) :
    gram χ hχ g h=inner ℂ (residual χ hχ g) (residual χ hχ h) := by
  rw [residual_inner,synthesis_gram,OriginalFrickeChannel.integral_inner]
  rfl

lemma hermitian (g h : SingularCusp χ→space) : conj (gram χ hχ g h)=gram χ hχ h g := by
  rw [gram_eq_inner,gram_eq_inner,inner_conj_symm]

/-- Positivity here follows from the actual residual Hilbert norm, with every correction retained. -/
lemma diagonal_re_eq_norm_sq (g : SingularCusp χ→space) :
    (gram χ hχ g g).re=‖residual χ hχ g‖^2 := by
  rw [gram_eq_inner]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

lemma diagonal_nonneg (g : SingularCusp χ→space) : 0≤(gram χ hχ g g).re := by
  rw [diagonal_re_eq_norm_sq]
  exact sq_nonneg _

end DirichletWeylBound.AllCuspResidualBoundarySpectral
