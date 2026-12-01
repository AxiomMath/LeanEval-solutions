module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspChartMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspHorizontalPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalSmoothTail
open MeasureTheory CuspidalZeroMode CuspChartMass CuspHorizontalPoincare CuspTailEnergy
open CuspNebentypus EffectiveNebentypus RationalCuspAtlas HyperbolicQuotient CompactQuotientL2
open CongruenceSubgroup KloostermanCosets
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- The genuine density estimate needs the singular mean only at the current height. -/
theorem density_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (i : Orbits q) {Y y : ℝ} (hY : 0 < Y) (hy : Y < y)
    (hs : ContDiff ℝ 1 (slice (q := q) F (matrix i) y))
    (hm : Singular χ (matrix i) → (∫ x in Set.Ico (0:ℝ) 1, slice (q := q) F (matrix i) y x) = 0) :
    massDensity (q := q) F (matrix i) y / y^2 ≤
      (atlasConstant χ / Y^2) * energyDensity (q := q) F (matrix i) y := by
  have hyp := hY.trans hy
  have hp := horizontal χ F hF (matrix i) y hyp
    (by simpa [slice_eq_line F (matrix i) y hyp] using hs) (by
      intro hi
      have hh := hm hi
      rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
        slice_eq_line F (matrix i) y hyp] at hh
      exact hh)
  rw [← slice_eq_line F (matrix i) y hyp] at hp
  change massDensity F (matrix i) y ≤ constant χ (matrix i) * energyDensity F (matrix i) y at hp
  have hp' := hp.trans (mul_le_mul_of_nonneg_right (constant_le_atlas χ i)
    (energyDensity_nonneg F (matrix i) y))
  have hyy : Y^2 ≤ y^2 := by nlinarith
  calc
    massDensity F (matrix i) y / y^2 ≤ (atlasConstant χ * energyDensity F (matrix i) y) / y^2 :=
      div_le_div_of_nonneg_right hp' (sq_nonneg y)
    _ ≤ (atlasConstant χ * energyDensity F (matrix i) y) / Y^2 :=
      div_le_div_of_nonneg_left (mul_nonneg (atlasConstant_nonneg χ) (energyDensity_nonneg F (matrix i) y))
        (sq_pos_of_pos hY) hyy
    _ = _ := by ring

/-- Horizontal zero means are required only almost everywhere, exactly as on the quotient class. -/
theorem tail_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (hm : AEZeroMode χ F) {Y : ℝ} (hY : 0 < Y) (i : Orbits q)
    (hs : ∀ y > Y, ContDiff ℝ 1 (slice (q := q) F (matrix i) y)) :
    tailMass (q := q) F (matrix i) Y ≤
      ENNReal.ofReal (atlasConstant χ / Y^2) * tailEnergy (q := q) F (matrix i) Y := by
  have hmean : ∀ᵐ y ∂volume.restrict (Set.Ioi Y), Singular χ (matrix i) →
      (∫ x in Set.Ico (0:ℝ) 1, slice (q := q) F (matrix i) y x) = 0 := by
    by_cases hi : Singular χ (matrix i)
    · have hh := (hm i hi).filter_mono (ae_mono (Measure.restrict_mono
        (Set.Ioi_subset_Ioi hY.le) le_rfl))
      filter_upwards [hh] with y hy
      exact fun _ => hy.2
    · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim)
  unfold tailMass tailEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hmean] with y hy hm'
  rw [← ENNReal.ofReal_mul (div_nonneg (atlasConstant_nonneg χ) (sq_nonneg Y))]
  exact ENNReal.ofReal_le_ofReal (density_bound χ F hF i hY hy (hs y hy) hm')

/-- Actual quotient tail control for every smooth equivariant representative of the precise
cuspidal zero-mode submodule. The energy is the actual horizontal chart energy above height one. -/
theorem quotient_tail_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (gamma0Domain q)))
    (hm : hFL.toLp F ∈ zeroModeSubmodule χ)
    (hs : ∀ i : Orbits q, ∀ y > (1:ℝ), ContDiff ℝ 1 (slice (q := q) F (matrix i) y))
    {Y : ℝ} (hY : 1 ≤ Y) :
    quotientTail (hFL.toLp F) Y ≤ ENNReal.ofReal (atlasConstant χ / Y^2) *
      ∑ i : Orbits q, tailEnergy (q := q) F (matrix i) 1 := by
  have hFA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = character χ g * F z := by
    intro g z
    obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
    rw [gamma0Projection_smul,character_projection]
    exact hF a z
  have hzero := (mem_iff_representative χ F hFm hFA hFL).mp hm
  rw [quotientTail_representative,actualTail_eq_sum χ F hFm hF hY
    (fun i y hy => hs i y (hY.trans_lt hy)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (tail_bound χ F hF hzero (lt_of_lt_of_le zero_lt_one hY) i
    (fun y hy => hs i y (hY.trans_lt hy))).trans
    (mul_le_mul' le_rfl (tailEnergy_mono F (matrix i) hY))

end DirichletWeylBound.CuspidalSmoothTail
