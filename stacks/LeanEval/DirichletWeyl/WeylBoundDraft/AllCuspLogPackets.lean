module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogCuspTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalIncompleteEisenstein

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspLogPackets
open Complex MeasureTheory CompactQuotientL2 CuspNebentypus RationalCuspAtlas
open CompactLogCuspTests WeightedGradientL2 EffectiveNebentypus
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Precisely the singular members of the genuine finite normalized cusp atlas. -/
abbrev SingularCusp := {i : Orbits q // Singular χ (matrix i)}

instance finite_singularCusp : Finite (SingularCusp χ) := inferInstanceAs (Finite {i : Orbits q // Singular χ (matrix i)})

/-- The actual transported compact Poincare seed for a compact logarithmic packet. -/
def seed (i : SingularCusp χ) (g : Test) : SmoothSeed :=
  OriginalIncompleteEisenstein.seed (q:=q) (matrix i.val) (toHeight g)

/-- Genuine full-group compact-log incomplete Poincare packet at the specified singular cusp. -/
def packet (i : SingularCusp χ) (g : Test) : DomainL2 q :=
  OriginalIncompleteEisenstein.value χ (matrix i.val) (toHeight g)

lemma packet_eq_original (i : SingularCusp χ) (g : Test) : packet χ i g =
    OriginalIncompleteEisenstein.value χ (matrix i.val) (toHeight g) := rfl

/-- Its literal pointwise representative is the original finite-overlap Poincare series. -/
def series (i : SingularCusp χ) (g : Test) : UpperHalfPlane → ℂ :=
  WeightedCompactPoincare.wseries (character χ) (seed χ i g).val

lemma series_automorphic (i : SingularCusp χ) (g : Test)
    (a : HyperbolicQuotient.effectiveGamma0 q) (z : UpperHalfPlane) :
    series χ i g (a • z) = character χ a * series χ i g z :=
  WeightedCompactPoincare.wseries_smul (character χ) _ a z

lemma series_memLp (i : SingularCusp χ) (g : Test) :
    MemLp (series χ i g) 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q)) :=
  CompactQuotientL2.wseries_memLp (character χ) (norm_character χ)
    (seed χ i g).property.1 (seed χ i g).property.2.continuous

lemma packet_ae (i : SingularCusp χ) (g : Test) :
    (packet χ i g : UpperHalfPlane → ℂ) =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
      series χ i g := (series_memLp χ i g).coeFn_toLp

/-- The original compact seed has only finitely many active group summands locally. -/
lemma finite_overlap (i : SingularCusp χ) (g : Test) (z : UpperHalfPlane) :
    ∃ s : Finset (HyperbolicQuotient.effectiveGamma0 q), ∀ᶠ w in nhds z,
      ∀ a ∉ s, WeightedCompactPoincare.wterm (character χ) (seed χ i g).val a w=0 :=
  WeightedCompactPoincare.wfinite_locally (character χ) (seed χ i g).property.1 z

/-- Exact original hyperbolic unfolding, including both density and width normalization. -/
theorem inner_packet (F : DomainL2 q) (i : SingularCusp χ) (g : Test) :
    inner ℂ F (packet χ i g) = ∫ y : ℝ, (toHeight g).val y •
      HorizontalMeanPairing.mean (fun z => CuspidalZeroMode.representative χ F
        (CuspScaling.scaling q (matrix i.val) • z)) y :=
  OriginalIncompleteEisenstein.inner_eq_mean χ F (matrix i.val) i.property (toHeight g)

lemma integrable_pair (F : DomainL2 q) (i : SingularCusp χ) (g : Test) :
    Integrable (fun y : ℝ => (toHeight g).val y •
      HorizontalMeanPairing.mean (fun z => CuspidalZeroMode.representative χ F
        (CuspScaling.scaling q (matrix i.val) • z)) y) :=
  OriginalIncompleteEisenstein.integrable_mean_pair χ F (matrix i.val) (toHeight g)

end DirichletWeylBound.AllCuspLogPackets
