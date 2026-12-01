module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHeckeFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspFourierReconstruction
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductFourierL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSliceAE
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspEndDisjointness

set_option maxSynthPendingDepth 3

/-!
# Uniqueness of an L² class from its Fourier modes at the cusp `∞`

If all the literal Fourier modes `CuspFourierMode.mode χ f 1 n` (for all `n : ℤ`, including `n = 0`) vanish
for almost every height, then `f = 0` in `DomainL2 q`.  (Fourier–Parseval on bands, then
`T`-invariance of the representative.)
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction CuspFourierMode UnitIntervalFourier
  CuspBandMeasure KloostermanCosets
open scoped ENNReal
variable {q : ℕ} [NeZero q]

local instance horizontal_probability' : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) :=
  ⟨by simp⟩

/-- On every positive band the pulled-back representative vanishes if all modes vanish. -/
theorem pull_ae_zero_of_modes (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (h : ∀ n : ℤ, mode χ f 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    pull (q := q) (representative χ f) 1 =ᵐ[bandMeasure a b] 0 := by
  have hm := measurable_pull (q := q) (measurable_representative χ f) 1
  have hf : MemLp (pull (q := q) (representative χ f) 1) 2
      ((volume.restrict (Set.Ico (0:ℝ) 1)).prod (volume.restrict (Set.Icc a b))) := memLp_pull χ f 1 ha hab
  have hy : ∀ n : ℤ, ∀ᵐ p ∂((volume.restrict (Set.Ico (0:ℝ) 1)).prod (volume.restrict (Set.Icc a b))),
      mode χ f 1 n p.2 = 0 := by
    intro n
    have h1 : ∀ᵐ y ∂(volume.restrict (Set.Icc a b)), mode χ f 1 n y = 0 :=
      ae_restrict_of_ae_restrict_of_subset (fun y hy => lt_of_lt_of_le ha hy.1) (h n)
    exact (measurePreserving_snd (μ := volume.restrict (Set.Ico (0:ℝ) 1))
      (ν := volume.restrict (Set.Icc a b))).quasiMeasurePreserving.ae h1
  have hall := ae_all_iff.mpr hy
  have hpoly : ∀ s : Finset ℤ, ProductFourierL2.poly (pull (q := q) (representative χ f) 1) s
      =ᵐ[(volume.restrict (Set.Ico (0:ℝ) 1)).prod (volume.restrict (Set.Icc a b))] 0 := by
    intro s
    filter_upwards [hall] with p hp
    simp only [ProductFourierL2.poly, IntervalFourierL2.poly, Pi.zero_apply]
    refine Finset.sum_eq_zero fun n _ => ?_
    have : coeff (fun x => pull (q := q) (representative χ f) 1 (x, p.2)) n = mode χ f 1 n p.2 := rfl
    rw [this, hp n, zero_mul]
  have ht := ProductFourierL2.tendsto_error (volume.restrict (Set.Icc a b)) hm hf
  have hconst : ∀ N : ℕ, ∫ p, ‖pull (q := q) (representative χ f) 1 p -
      ProductFourierL2.poly (pull (q := q) (representative χ f) 1) (Finset.Icc (-(N:ℤ)) (N:ℤ)) p‖^2
        ∂((volume.restrict (Set.Ico (0:ℝ) 1)).prod (volume.restrict (Set.Icc a b))) =
      ∫ p, ‖pull (q := q) (representative χ f) 1 p‖^2
        ∂((volume.restrict (Set.Ico (0:ℝ) 1)).prod (volume.restrict (Set.Icc a b))) := by
    intro N
    apply integral_congr_ae
    filter_upwards [hpoly (Finset.Icc (-(N:ℤ)) (N:ℤ))] with p hp
    simp only [hp, Pi.zero_apply, sub_zero]
  simp_rw [hconst] at ht
  have h0 := tendsto_nhds_unique tendsto_const_nhds ht
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) hi).mp h0
  filter_upwards [this] with p hp
  simpa using hp


/-- The representative vanishes almost everywhere on the unit strip `0 ≤ Re < 1`. -/
theorem representative_ae_zero_strip (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (h : ∀ n : ℤ, mode χ f 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0) :
    ∀ᵐ z ∂(volume.restrict (CuspEndDisjointness.strip 0)), representative χ f z = 0 := by
  have hrect : ∀ᵐ p ∂((volume.restrict (Set.Ico (0:ℝ) 1)).prod (volume.restrict (Set.Ioi (0:ℝ)))),
      representative χ f (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ)) = 0 := by
    rw [Measure.prod_restrict]
    have hU : Set.Ico (0:ℝ) 1 ×ˢ Set.Ioi (0:ℝ) ⊆ ⋃ m : ℕ, Set.Ico (0:ℝ) 1 ×ˢ Set.Icc (1/((m:ℝ)+1)) ((m:ℝ)+1) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (max y (1/y))
      simp only [Set.mem_iUnion]
      refine ⟨m, hx, ?_, ?_⟩
      · have : 1 / y < (m:ℝ) + 1 := by linarith [le_max_right y (1/y)]
        rw [div_le_iff₀ (by positivity)]
        have := (div_lt_iff₀ hy).mp this
        linarith
      · linarith [le_max_left y (1/y)]
    refine ae_restrict_of_ae_restrict_of_subset hU ((ae_restrict_iUnion_iff _ _).mpr fun m => ?_)
    have hm1 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
    have hm2 : 1/((m:ℝ)+1) ≤ (m:ℝ)+1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have := pull_ae_zero_of_modes χ f h hm1 hm2
    unfold bandMeasure at this
    rw [Measure.prod_restrict] at this
    filter_upwards [this] with p hp
    simpa [pull, OriginalInfinityZeroMode.scaling_one] using hp
  have hmeas : Measurable (fun z => ENNReal.ofReal ‖representative χ f z‖) :=
    (measurable_representative χ f).norm.ennreal_ofReal
  have hl : (∫⁻ z in CuspEndDisjointness.strip 0, ENNReal.ofReal ‖representative χ f z‖) = 0 := by
    rw [CuspCoordinateMeasure.strip_lintegral _ hmeas le_rfl]
    have hmp : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1/p.2^2) *
        ENNReal.ofReal ‖representative χ f (UpperHalfPlane.ofComplex (⟨p.1, p.2⟩ : ℂ))‖) :=
      (measurable_const.div (measurable_snd.pow_const 2)).ennreal_ofReal.mul
        (hmeas.comp (CuspCoordinateMeasure.measurable_ofComplex.comp
          Complex.measurableEquivRealProd.symm.measurable))
    rw [← lintegral_prod_symm (μ := volume.restrict (Set.Ico (0:ℝ) 1))
      (ν := volume.restrict (Set.Ioi (0:ℝ))) _ hmp.aemeasurable]
    rw [lintegral_congr_ae (g := fun _ => 0)]
    · simp
    · filter_upwards [hrect] with p hp
      simp [hp]
  have hz := (lintegral_eq_zero_iff hmeas).mp hl
  filter_upwards [hz] with z hz
  simpa using hz


/-- The representative vanishes a.e. on `ℍ`, by invariance under the integral translations. -/
theorem representative_ae_zero (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (h : ∀ n : ℤ, mode χ f 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0) :
    representative χ f =ᵐ[volume] 0 := by
  have hs := representative_ae_zero_strip χ f h
  rw [ae_restrict_iff' (CuspStripMeasure.measurable_strip 0)] at hs
  have hk : ∀ k : ℤ, ∀ᵐ z : UpperHalfPlane ∂volume,
      translation (-k) • z ∈ CuspEndDisjointness.strip 0 → representative χ f z = 0 := by
    intro k
    have := (measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ (translation (-k)))
      (volume : Measure UpperHalfPlane)).quasiMeasurePreserving.ae hs
    filter_upwards [this] with z hz hmem
    change translation (-k) • z ∈ CuspEndDisjointness.strip 0 → _ at hz
    have h2 : representative χ f (translation (-k) • z) = 0 := hz hmem
    rwa [OriginalPrimeHeckeFourier.representative_translation] at h2
  filter_upwards [ae_all_iff.mpr hk] with z hz
  have hre : ∀ k : ℤ, (translation (-k) • z).re = z.re - k := by
    intro k
    rw [translation_eq_T_zpow, UpperHalfPlane.modular_T_zpow_smul]
    simp [sub_eq_add_neg]
    ring
  refine hz ⌊z.re⌋ ?_
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]; linarith [Int.floor_le z.re]
  · rw [hre]; linarith [Int.lt_floor_add_one z.re]
  · have : (translation (-⌊z.re⌋) • z).im = z.im := by
      rw [translation_eq_T_zpow, UpperHalfPlane.modular_T_zpow_smul]; simp
    rw [this]; exact z.im_pos

/-- An `L²` class all of whose Fourier modes at `∞` vanish (for a.e. height) is zero. -/
theorem eq_zero_of_modes (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (h : ∀ n : ℤ, mode χ f 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0) : f = 0 := by
  have key := (EquivariantDomainL2.ae_domain_iff (EffectiveNebentypus.character χ)
    (F := representative χ f) (G := fun _ => (0:ℂ))
    (representative_automorphic χ f) (fun g z => by simp)).mpr (representative_ae_zero χ f h)
  apply Lp.ext
  exact (representative_ae_domain χ f).symm.trans (key.trans (Lp.coeFn_zero _ _ _).symm)

end DirichletWeylBound.POS
