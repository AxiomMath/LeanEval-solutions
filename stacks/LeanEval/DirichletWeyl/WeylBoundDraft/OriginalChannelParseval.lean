module

public import LeanEval.DirichletWeyl.WeylBoundDraft.IsometricChannelDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelStandardDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareParseval

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalChannelParseval
open Complex MeasureTheory CompactQuotientL2 PoincareDomainL2
open OriginalChannelProjection OriginalChannelStandardDensity NonquadraticLogarithmicChannel
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- The genuine original residual after removing both cusp and infinity channel projections. -/
def residual (F : DomainL2 q) : DomainL2 q :=
  IsometricChannelDecomposition.residual (channel χ hχ) (OriginalPoincareParseval.remainder χ F)

lemma projection_remainder (F : DomainL2 q) :
    projection χ hχ (OriginalPoincareParseval.remainder χ F)=projection χ hχ F := by
  rw [OriginalPoincareParseval.remainder,map_sub,
    projection_cusp χ hχ _ (OriginalPoincareParseval.project χ F).property,sub_zero]

/-- Exact original Gram formula with actual cusp spectrum, actual continuous channel, and residual. -/
theorem inner_identity {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F G : DomainL2 q) :
    inner ℂ G F = (∑' i, OriginalPoincareParseval.coefficient χ e F i*
      conj (OriginalPoincareParseval.coefficient χ e G i)) +
      (2*Real.pi)⁻¹ • (∫ t : ℝ, inner ℂ (standardTransform χ hχ G t) (standardTransform χ hχ F t)) +
      inner ℂ (residual χ hχ G) (residual χ hχ F) := by
  have hh := IsometricChannelDecomposition.inner_identity (channel χ hχ)
    (OriginalPoincareParseval.remainder χ G) (OriginalPoincareParseval.remainder χ F)
  change inner ℂ (OriginalPoincareParseval.remainder χ G) (OriginalPoincareParseval.remainder χ F) =
    inner ℂ (projection χ hχ (OriginalPoincareParseval.remainder χ G))
      (projection χ hχ (OriginalPoincareParseval.remainder χ F))+
        inner ℂ (residual χ hχ G) (residual χ hχ F) at hh
  rw [projection_remainder,projection_remainder,OriginalChannelStandardDensity.integral_inner] at hh
  rw [OriginalPoincareParseval.inner_identity χ e F G,hh,add_assoc]

/-- The diagonal residual is a genuine squared norm, not an assumed nonnegative spectral term. -/
theorem norm_sq_identity {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F : DomainL2 q) :
    ‖F‖^2 = (∑' i, ‖OriginalPoincareParseval.coefficient χ e F i‖^2)+
      (2*Real.pi)⁻¹*(∫ t : ℝ, ‖standardTransform χ hχ F t‖^2)+‖residual χ hχ F‖^2 := by
  have hh := IsometricChannelDecomposition.norm_sq_identity (channel χ hχ)
    (OriginalPoincareParseval.remainder χ F)
  change ‖OriginalPoincareParseval.remainder χ F‖^2 =
    ‖projection χ hχ (OriginalPoincareParseval.remainder χ F)‖^2+‖residual χ hχ F‖^2 at hh
  rw [projection_remainder,integral_norm_sq] at hh
  have hc := ClosedSubspaceDiagonal.diagonal_identity (CuspidalZeroModeClosed.closedSubmodule χ) e F
  change ‖F‖^2=(∑' i, ‖OriginalPoincareParseval.coefficient χ e F i‖^2)+
    ‖OriginalPoincareParseval.remainder χ F‖^2 at hc
  rw [hc,hh,add_assoc]

/-- Genuine cusp-plus-selected-channel Bessel inequality for every original quotient vector. -/
theorem joint_bessel {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ)) (F : DomainL2 q) :
    (∑' i, ‖OriginalPoincareParseval.coefficient χ e F i‖^2)+
      (2*Real.pi)⁻¹*(∫ t : ℝ, ‖standardTransform χ hχ F t‖^2) ≤ ‖F‖^2 := by
  rw [norm_sq_identity χ hχ e F]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Literal original Poincare coefficients and channel density are controlled by its geometric Gram. -/
theorem poincare_bessel {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    (∑' i, ‖OriginalPoincareParseval.coefficient χ e (value χ n φ hφ ha hs) i‖^2)+
      (2*Real.pi)⁻¹*(∫ t : ℝ, ‖standardTransform χ hχ (value χ n φ hφ ha hs) t‖^2) ≤
      (PoincareGram.gram χ n n φ φ).re := by
  rw [gram_eq_inner χ n n φ φ hφ hφ ha ha hs hs]
  exact (joint_bessel χ hχ e _).trans_eq (norm_sq_eq_re_inner (𝕜:=ℂ) _)

/-- The exact cusp-plus-channel formula equals the original finite Kloosterman expansion,
with every remaining original component retained. -/
theorem spectral_geometric {ι : Type*}
    (e : HilbertBasis ι ℂ (CuspidalZeroModeClosed.closedSubmodule χ))
    (n m : ℤ) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0<a) (hc : 0<c)
    (hs : Function.support φ ⊆ Set.Icc a b) (ht : Function.support ψ ⊆ Set.Icc c d) :
    (∑' i, OriginalPoincareParseval.coefficient χ e (value χ n φ hφ ha hs) i*
      conj (OriginalPoincareParseval.coefficient χ e (value χ m ψ hψ hc ht) i)) +
      (2*Real.pi)⁻¹ • (∫ t : ℝ,
        inner ℂ (standardTransform χ hχ (value χ m ψ hψ hc ht) t)
          (standardTransform χ hχ (value χ n φ hφ ha hs) t)) +
      inner ℂ (residual χ hχ (value χ m ψ hψ hc ht)) (residual χ hχ (value χ n φ hφ ha hs)) =
      (if n=m then ∫ y in Set.Ioi (0:ℝ), PoincareGram.diagonalKernel φ ψ y else 0)+
        ∑ C∈PoincareGram.levelCutoff q a c ha hc,
          PoincareGram.gramCoefficient χ n m ((PoincareFourier.levelModulusEquiv q).symm C)*
            ∫ y in Set.Ioi (0:ℝ), ∫ v : ℝ, PoincareGram.gramKernel n m φ ψ (C.val:ℝ) y v := by
  rw [← inner_identity χ hχ e,← gram_eq_inner χ n m φ ψ hφ hψ ha hc hs ht]
  exact PoincareGram.gram_finite_expansion_level_moduli χ n m φ ψ hφ hψ ha hc hs ht

end DirichletWeylBound.OriginalChannelParseval
