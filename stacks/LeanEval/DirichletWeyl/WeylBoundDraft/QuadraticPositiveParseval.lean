module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPositiveStructure
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenBilinear
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticSelectedL1

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPositiveParseval
open Complex MeasureTheory Set CompactQuotientL2 OriginalReflectionParity OriginalCubicSpectralBasis
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

/-- The true residual after cusp projection and the genuine positive quadratic channel projection. -/
def residual (F : DomainL2 q) : DomainL2 q :=
  IsometricChannelDecomposition.residual (QuadraticPositiveFricke.channel χ hχ)
    (OriginalPoincareParseval.remainder χ F)

lemma projection_remainder (F : DomainL2 q) :
    QuadraticPositiveFricke.projection χ hχ (OriginalPoincareParseval.remainder χ F)=
      QuadraticPositiveFricke.projection χ hχ F := by
  rw [OriginalPoincareParseval.remainder,map_sub,
    QuadraticPositiveStructure.projection_cusp χ hχ _ (OriginalPoincareParseval.project χ F).property,sub_zero]

/-- The actual residual is orthogonal to the genuine selected positive-frequency channel. -/
lemma restriction_residual (F : DomainL2 q) :
    QuadraticPositiveFricke.restriction χ hχ (residual χ hχ F)=0 :=
  IsometricChannelDecomposition.restriction_residual (QuadraticPositiveFricke.channel χ hχ)
    (OriginalPoincareParseval.remainder χ F)

lemma projection_residual (F : DomainL2 q) :
    QuadraticPositiveFricke.projection χ hχ (residual χ hχ F)=0 := by
  change QuadraticPositiveFricke.channel χ hχ
    (QuadraticPositiveFricke.restriction χ hχ (residual χ hχ F))=0
  rw [restriction_residual,map_zero]

/-- The same residual remains in the genuine cusp orthogonal complement. -/
lemma residual_cusp_orthogonal (F : DomainL2 q) :
    residual χ hχ F∈(CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  have hr := (Submodule.mem_orthogonal _ _).mp (OriginalPoincareParseval.remainder_mem χ F) v hv
  have hp := IsometricChannelProjection.inner_projection (QuadraticPositiveFricke.channel χ hχ)
    v (OriginalPoincareParseval.remainder χ F)
  change inner ℂ v (QuadraticPositiveFricke.projection χ hχ (OriginalPoincareParseval.remainder χ F))=
    inner ℂ (QuadraticPositiveFricke.restriction χ hχ v)
      (QuadraticPositiveFricke.restriction χ hχ (OriginalPoincareParseval.remainder χ F)) at hp
  rw [QuadraticPositiveStructure.restriction_cusp χ hχ v hv,inner_zero_left] at hp
  change inner ℂ v (OriginalPoincareParseval.remainder χ F-
    QuadraticPositiveFricke.projection χ hχ (OriginalPoincareParseval.remainder χ F))=0
  rw [inner_sub_right,hr,hp,sub_self]

lemma inner_projection_identity {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F G : DomainL2 q) :
    inner ℂ G F=(∑'k,OriginalPoincareParseval.coefficient χ e F k*
      conj (OriginalPoincareParseval.coefficient χ e G k))+
      inner ℂ (QuadraticPositiveFricke.projection χ hχ G) (QuadraticPositiveFricke.projection χ hχ F)+
      inner ℂ (residual χ hχ G) (residual χ hχ F) := by
  have H := IsometricChannelDecomposition.inner_identity (QuadraticPositiveFricke.channel χ hχ)
    (OriginalPoincareParseval.remainder χ G) (OriginalPoincareParseval.remainder χ F)
  change inner ℂ (OriginalPoincareParseval.remainder χ G) (OriginalPoincareParseval.remainder χ F)=
    inner ℂ (QuadraticPositiveFricke.projection χ hχ (OriginalPoincareParseval.remainder χ G))
      (QuadraticPositiveFricke.projection χ hχ (OriginalPoincareParseval.remainder χ F))+
    inner ℂ (residual χ hχ G) (residual χ hχ F) at H
  rw [projection_remainder,projection_remainder] at H
  rw [OriginalPoincareParseval.inner_identity χ e F G,H,add_assoc]

/-- Genuine cusp-plus-positive-halfline Parseval, retaining every remaining original component. -/
theorem inner_identity {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F G : DomainL2 q) :
    inner ℂ G F=(∑'k,OriginalPoincareParseval.coefficient χ e F k*
      conj (OriginalPoincareParseval.coefficient χ e G k))+
      (2*Real.pi)⁻¹ • (∫t in Ioi (0:ℝ),QuadraticSelectedL1.density χ F G t)+
      inner ℂ (residual χ hχ G) (residual χ hχ F) := by
  rw [inner_projection_identity χ hχ e F G,QuadraticPositiveFricke.integral_inner]
  rfl

/-- Exact diagonal decomposition, with the positive-halfline density and actual residual squared norm. -/
theorem norm_sq_identity {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F : DomainL2 q) :
    ‖F‖^2=(∑'k,‖OriginalPoincareParseval.coefficient χ e F k‖^2)+
      (2*Real.pi)⁻¹*(∫t in Ioi (0:ℝ),‖QuadraticFrickeChannel.standardTransform χ F t‖^2)+
      ‖residual χ hχ F‖^2 := by
  have H := IsometricChannelDecomposition.norm_sq_identity (QuadraticPositiveFricke.channel χ hχ)
    (OriginalPoincareParseval.remainder χ F)
  change ‖OriginalPoincareParseval.remainder χ F‖^2=
    ‖QuadraticPositiveFricke.projection χ hχ (OriginalPoincareParseval.remainder χ F)‖^2+
      ‖residual χ hχ F‖^2 at H
  rw [projection_remainder,QuadraticPositiveFricke.integral_norm_sq] at H
  have hc := ClosedSubspaceDiagonal.diagonal_identity (CuspidalZeroModeClosed.closedSubmodule χ) e F
  change ‖F‖^2=(∑'k,‖OriginalPoincareParseval.coefficient χ e F k‖^2)+
    ‖OriginalPoincareParseval.remainder χ F‖^2 at hc
  rw [hc,H,add_assoc]

lemma residual_norm {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F : DomainL2 q) :
    ‖residual χ hχ F‖≤‖F‖ := by
  have H := norm_sq_identity χ hχ e F
  have hc : 0≤∑'k,‖OriginalPoincareParseval.coefficient χ e F k‖^2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hp : 0≤(2*Real.pi)⁻¹*(∫t in Ioi (0:ℝ),‖QuadraticFrickeChannel.standardTransform χ F t‖^2) :=
    mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

/-- Actual quadratic even bilinear trace with true positive-halfline selection and complex residual. -/
theorem even_identity (B : Basis χ) (F G : DomainL2 q) :
    (inner ℂ G F+inner ℂ G (OriginalReflection.operator χ F))/2=
      (∑'k,OriginalEvenBilinear.cuspProduct B F G k)+
      (2*Real.pi)⁻¹ • (∫t in Ioi (0:ℝ),QuadraticSelectedL1.density χ F G t)+
      inner ℂ (residual χ hχ (evenPart χ G)) (residual χ hχ (evenPart χ F)) := by
  rw [←OriginalEvenBilinear.half_inner,
    inner_projection_identity χ hχ B.e (evenPart χ F) (evenPart χ G),
    QuadraticPositiveStructure.projection_evenPart,QuadraticPositiveStructure.projection_evenPart,
    QuadraticPositiveFricke.integral_inner]
  simp only [OriginalEvenBilinear.cuspProduct_eq,QuadraticSelectedL1.density]

lemma even_residual_bound (B : Basis χ) (F G : DomainL2 q) :
    ‖inner ℂ (residual χ hχ (evenPart χ G)) (residual χ hχ (evenPart χ F))‖≤‖F‖*‖G‖ := by
  apply (norm_inner_le_norm _ _).trans
  rw [mul_comm ‖F‖]
  exact mul_le_mul ((residual_norm χ hχ B.e _).trans (OriginalEvenHilbert.norm_even_le χ G))
    ((residual_norm χ hχ B.e _).trans (OriginalEvenHilbert.norm_even_le χ F)) (norm_nonneg _) (norm_nonneg _)

end DirichletWeylBound.QuadraticPositiveParseval
