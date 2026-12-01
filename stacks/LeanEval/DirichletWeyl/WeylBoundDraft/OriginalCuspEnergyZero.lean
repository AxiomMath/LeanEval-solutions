module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalClosedBand
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspBesselSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeBesselProfiles

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspEnergyZero
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian
open AutomorphicClosedForm CuspBandRestriction CuspBandMeasure CuspFourierMode
open scoped ENNReal
variable {q : ℕ} [NeZero q]
local instance : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩

/-- Zero original closed energy annihilates each genuine cusp-band restriction. -/
theorem restriction_zero (χ : DirichletCharacter ℂ q)
    (u : FormDomain (character χ) (norm_character χ))
    (hc : inclusion (character χ) (norm_character χ) u ∈ CuspidalZeroModeClosed.closedSubmodule χ)
    (hg : closedGradient (character χ) (norm_character χ) u=0)
    (i : RationalCuspAtlas.Orbits q) {b : ℝ} (hb : 1≤b) :
    restriction χ (RationalCuspAtlas.matrix i) zero_lt_one hb
      (inclusion (character χ) (norm_character χ) u)=0 := by
  have h := CuspidalClosedBand.band_bound χ u hc hb
  rw [hg,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at h
  have hi : ‖restriction χ (RationalCuspAtlas.matrix i) zero_lt_one hb
      (inclusion (character χ) (norm_character χ) u)‖^2≤0 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg
      ‖restriction χ (RationalCuspAtlas.matrix j) zero_lt_one hb
        (inclusion (character χ) (norm_character χ) u)‖) (Finset.mem_univ i)).trans h
  apply norm_eq_zero.mp
  have hn := norm_nonneg (restriction χ (RationalCuspAtlas.matrix i) zero_lt_one hb
    (inclusion (character χ) (norm_character χ) u))
  nlinarith

/-- Vanishing of the actual local restriction forces every actual Fourier mode to vanish AE. -/
theorem mode_zero_of_restriction (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (hr : restriction χ σ ha hab f=0) (n : ℤ) :
    mode χ f σ n =ᵐ[volume.restrict (Set.Icc a b)] 0 := by
  have hp : pull (q := q) (CuspidalZeroMode.representative χ f) σ =ᵐ[bandMeasure a b] 0 := by
    have h := (restriction_ae χ f σ ha hab).symm
    rw [hr] at h
    exact h.trans (Lp.coeFn_zero ℂ 2 (bandMeasure a b))
  have hw : weightedPull χ f σ n =ᵐ[bandMeasure a b] 0 := by
    filter_upwards [hp] with p hp
    simp only [weightedPull,hp,Pi.zero_apply,mul_zero]
  have hm := ProductMeanL2.mean_congr (volume.restrict (Set.Ico (0:ℝ) 1))
    (volume.restrict (Set.Icc a b)) hw
  filter_upwards [hm] with y hy
  change (∫ x in Set.Ico (0:ℝ) 1, weightedPull χ f σ n (x,y)) =
    (∫ x in Set.Ico (0:ℝ) 1, (0:ℂ)) at hy
  simpa only [mode,Pi.zero_apply,integral_zero] using hy

/-- The actual nonzero K tail cancels every coefficient when the original closed gradient is zero. -/
theorem coefficient_zero (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (hg : closedGradient (character χ) (norm_character χ) (formLift (character χ) (norm_character χ) u)=0)
    (i : RationalCuspAtlas.Orbits q) (hs : CuspNebentypus.Singular χ (RationalCuspAtlas.matrix i))
    (n : ℤ) : OriginalCuspBesselSeries.coefficient χ u lam he i hs n=0 := by
  by_cases hn : n=0
  · subst n
    exact OriginalCuspBesselSeries.coefficient_zero χ u lam he i hs
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have hA : 0<2*Real.pi*|(n:ℝ)| := by positivity
  obtain ⟨Y,hY,hne⟩ := BesselKGrowingCompanion.exists_nonzero_tail
    (Complex.sqrt (1/4-(lam:ℂ))) hA
  let a : ℝ := max Y 1
  have ha : 0<a := zero_lt_one.trans_le (le_max_right _ _)
  have hb : 1≤a+1 := by have := le_max_right Y 1; dsimp [a]; linarith
  have hr := restriction_zero χ (formLift (character χ) (norm_character χ) u)
    (by simpa only [inclusion_lift] using hc) hg i hb
  rw [inclusion_lift] at hr
  have hz := mode_zero_of_restriction χ u.val (RationalCuspAtlas.matrix i) zero_lt_one hb hr n
  have hzp := hz.filter_mono (ae_mono (Measure.restrict_mono
    (show Set.Ioo a (a+1) ⊆ Set.Icc 1 (a+1) from fun y hy =>
      ⟨(le_max_right Y 1).trans hy.1.le,hy.2.le⟩) le_rfl))
  have hp := (OriginalCuspBesselSeries.coefficient_spec χ u lam he i hs n hn).filter_mono
    (ae_mono (Measure.restrict_mono (show Set.Ioo a (a+1) ⊆ Set.Ioi (0:ℝ) from
      fun y hy => ha.trans hy.1) le_rfl))
  obtain ⟨y,hy,hyz,hyp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp : volume (Set.Ioo a (a+1))≠0) (hzp.and hp)
  have hny := hne y ((le_max_left Y 1).trans hy.1.le)
  rw [BesselKSpatialJets.radial_eq _ _ (ha.trans hy.1)] at hny
  have hm : OriginalCuspBesselSeries.coefficient χ u lam he i hs n *
      OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) n y=0 := by
    exact hyp.symm.trans hyz
  exact (mul_eq_zero.mp hm).resolve_right hny

end DirichletWeylBound.OriginalCuspEnergyZero
