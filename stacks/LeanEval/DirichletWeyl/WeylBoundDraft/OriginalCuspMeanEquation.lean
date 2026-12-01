module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalResolventCuspDistribution
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanLaplacianPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateAutomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroModeClosed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspMeanEquation
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open EffectiveNebentypus AutomorphicVariationalResolvent CompactEuclideanGreen
open CuspScaling CuspNebentypus HorizontalMeanPairing HorizontalMeanLaplacianPairing
open HorizontalSecondSeed
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q]

/-- Every canonical representative has actual period one at every genuine singular cusp. -/
theorem representative_periodic (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (hs : Singular χ σ) (y : ℝ) (hy : 0 < y) :
    Function.Periodic
      (fun x => representative χ f (scaling q σ • ofComplex (⟨x,y⟩:ℂ))) 1 := by
  have hF : ∀ g : CongruenceSubgroup.Gamma0 q, ∀ z : ℍ,
      representative χ f (g • z) = KloostermanCosets.nebentypus χ g * representative χ f z := by
    intro g z
    rw [← HyperbolicQuotient.gamma0Projection_smul, representative_automorphic, character_projection]
  intro x
  have he : ofComplex (⟨x+1,y⟩:ℂ) = (1:ℝ) +ᵥ ofComplex (⟨x,y⟩:ℂ) := by
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x+1,y⟩:ℂ)) hy,
      UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩:ℂ)) hy, Complex.ext_iff, add_comm]
  change representative χ f (scaling q σ • ofComplex (⟨x+1,y⟩:ℂ)) = _
  rw [he]
  exact CuspCoordinateAutomorphy.periodic χ hF σ hs _

/-- The original full resolvent gives the actual weak Euler equation for its cusp mean.
All test pairings, split terms, and changes of variables are proved integrable. -/
theorem forced (χ : DirichletCharacter ℂ q) (lam : ℝ) (hlam : 0 < lam)
    (f : DomainL2 q) (σ : KloostermanCosets.SL2) (hs : Singular χ σ)
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    (lam : ℂ) * (∫ y in Set.Ioi (0:ℝ), weight η y *
      mean (fun z => representative χ (resolvent (character χ) (norm_character χ) lam hlam f)
        (scaling q σ • z)) y) -
    (∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y *
      mean (fun z => representative χ (resolvent (character χ) (norm_character χ) lam hlam f)
        (scaling q σ • z)) y) =
    ∫ y in Set.Ioi (0:ℝ), weight η y * mean (fun z => representative χ f (scaling q σ • z)) y := by
  let u := resolvent (character χ) (norm_character χ) lam hlam f
  let U : ℍ → ℂ := fun z => representative χ u (scaling q σ • z)
  let F : ℍ → ℂ := fun z => representative χ f (scaling q σ • z)
  have huP := representative_periodic χ u σ hs
  have hfP := representative_periodic χ f σ hs
  have hiU := OriginalResolventCuspDistribution.seed_pair_integrable χ u σ
    (HorizontalMeanSeed.seed η hc hp hη)
  have hiF := OriginalResolventCuspDistribution.seed_pair_integrable χ f σ
    (HorizontalMeanSeed.seed η hc hp hη)
  obtain ⟨hsc,hsp⟩ := heightSq_support hc hp
  have hiX := OriginalResolventCuspDistribution.seed_pair_integrable χ u σ
    (HorizontalSecondSeed.seed (heightSq η) hsc hsp (heightSq_smooth hη))
  obtain ⟨hdc,hdp⟩ := vertical_second_support hc hp
  obtain ⟨hdsq,hdsqp⟩ := heightSq_support hdc hdp
  have hiY := OriginalResolventCuspDistribution.seed_pair_integrable χ u σ
    (HorizontalMeanSeed.seed (heightSq (deriv (deriv η))) hdsq hdsqp
      (heightSq_smooth (vertical_second_smooth hη)))
  have h := OriginalResolventCuspDistribution.weak_equation χ lam hlam f σ
    (HorizontalMeanSeed.seed η hc hp hη)
  change (lam : ℂ) * (∫ z : ℍ, HorizontalMeanSeed.tensor η z * conj (U z)) +
    (∫ z : ℍ, hypLap (HorizontalMeanSeed.tensor η) z * conj (U z)) =
    ∫ z : ℍ, HorizontalMeanSeed.tensor η z * conj (F z) at h
  rw [integral_tensor η U huP hiU, integral_lap_tensor η hη U huP hiX hiY,
    integral_tensor η F hfP hiF] at h
  exact h

/-- The literal conjugate mean agrees with the unchanged zero-mode predicate. -/
theorem mean_eq_zero_ae (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) (i : RationalCuspAtlas.Orbits q)
    (hi : Singular χ (RationalCuspAtlas.matrix i)) :
    (fun y => mean (fun z => representative χ f (scaling q (RationalCuspAtlas.matrix i) • z)) y)
      =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0 := by
  filter_upwards [hf i hi] with y hy
  change (∫ x in (0:ℝ)..1, conj (CuspTailEnergy.slice (q := q)
    (representative χ f) (RationalCuspAtlas.matrix i) y x)) = 0
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_conj,
    ← integral_Ico_eq_integral_Ioc, hy.2, map_zero]

/-- Every singular atlas cusp mean of Rλf, for original cuspidal f, solves the homogeneous
weak equation λ m/y² - m″ = 0 against every actual positive compact smooth height test. -/
theorem homogeneous (χ : DirichletCharacter ℂ q) (lam : ℝ) (hlam : 0 < lam)
    (f : DomainL2 q) (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (i : RationalCuspAtlas.Orbits q) (hi : Singular χ (RationalCuspAtlas.matrix i))
    (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) :
    (lam : ℂ) * (∫ y in Set.Ioi (0:ℝ), weight η y *
      mean (fun z => representative χ (resolvent (character χ) (norm_character χ) lam hlam f)
        (scaling q (RationalCuspAtlas.matrix i) • z)) y) -
    (∫ y in Set.Ioi (0:ℝ), deriv (deriv η) y *
      mean (fun z => representative χ (resolvent (character χ) (norm_character χ) lam hlam f)
        (scaling q (RationalCuspAtlas.matrix i) • z)) y) = 0 := by
  rw [forced χ lam hlam f (RationalCuspAtlas.matrix i) hi η hc hp hη]
  have he : (fun y => weight η y * mean (fun z => representative χ f
      (scaling q (RationalCuspAtlas.matrix i) • z)) y) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0 := by
    filter_upwards [mean_eq_zero_ae χ f hf i hi] with y hy
    simp only [hy, Pi.zero_apply, mul_zero]
  rw [integral_congr_ae he]
  exact integral_zero _ _

end DirichletWeylBound.OriginalCuspMeanEquation
