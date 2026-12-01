module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicClosedForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.NebentypusDirichletForm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspBandFormBound
open MeasureTheory CuspBandRestriction CuspBandPoincare CuspHorizontalPoincare
open CompactQuotientL2 RationalCuspAtlas WeightedGradientL2 WeightedCompactPoincare
open EffectiveNebentypus HyperbolicQuotient
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]

/-- Total flat mass of the complete original normalized cusp atlas in a finite height band. -/
def mass (χ : DirichletCharacter ℂ q) {b : ℝ} (hb : 1 ≤ b) (f : DomainL2 q) : ℝ :=
  ∑ i : Orbits q, ‖restriction χ (matrix i) zero_lt_one hb f‖ ^ 2

/-- The sum of singular mean errors on the same genuine finite band. -/
def meanError (χ : DirichletCharacter ℂ q) {b : ℝ} (hb : 1 ≤ b) (f : DomainL2 q) : ℝ :=
  ∑ i : Orbits q, error χ i zero_lt_one hb f

 theorem mass_nonneg (χ : DirichletCharacter ℂ q) {b : ℝ} (hb : 1 ≤ b) (f : DomainL2 q) :
    0 ≤ mass χ hb f := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

 theorem meanError_nonneg (χ : DirichletCharacter ℂ q) {b : ℝ} (hb : 1 ≤ b) (f : DomainL2 q) :
    0 ≤ meanError χ hb f := Finset.sum_nonneg (fun i _ => error_nonneg χ i zero_lt_one hb f)

/-- The full atlas finite-band inequality for an arbitrary ORIGINAL smooth test seed. -/
theorem seed_bound (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) {b : ℝ} (hb : 1 ≤ b) :
    mass χ hb (value (character χ) (norm_character χ) φ) ≤
      (2 * atlasConstant χ) * ‖gradient (character χ) (norm_character χ) φ‖ ^ 2 +
        2 * meanError χ hb (value (character χ) (norm_character χ) φ) := by
  let F := wseries (character χ) φ.val
  have hFm : Measurable F := (continuous_wseries (character χ) φ.property.1 φ.property.2.continuous).measurable
  have hFA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = character χ g * F z := wseries_smul _ _
  have hFL := wseries_memLp (character χ) (norm_character χ) φ.property.1 φ.property.2.continuous
  have hF : ∀ g : CongruenceSubgroup.Gamma0 q, ∀ z, F (g • z) = KloostermanCosets.nebentypus χ g * F z := by
    intro g z
    rw [← gamma0Projection_smul, hFA, character_projection]
  have hs (i : Orbits q) (y : ℝ) (hy : y ∈ Set.Icc (1:ℝ) b) :
      ContDiff ℝ 1 (CuspTailEnergy.slice (q := q) F (matrix i) y) :=
    (CuspSliceDerivatives.smooth_slice (q := q) F
      (contDiffOn_wchart _ φ.property.1 φ.property.2) (matrix i) (zero_lt_one.trans_le hy.1)).of_le (by simp)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => band_bound χ F hFm hFA hFL hF i hb (hs i))
  have hE := CuspGradientNorm.sum_tailEnergy_le_norm (character χ) (norm_character χ) φ (Y := 1) le_rfl
  have hA : 0 ≤ 2 * atlasConstant χ := mul_nonneg (by norm_num) (atlasConstant_nonneg χ)
  have he : ENNReal.ofReal (mass χ hb (value (character χ) (norm_character χ) φ)) ≤
      ENNReal.ofReal ((2 * atlasConstant χ) * ‖gradient (character χ) (norm_character χ) φ‖ ^ 2 +
        2 * meanError χ hb (value (character χ) (norm_character χ) φ)) := by
    calc
      _ = ∑ i : Orbits q, ENNReal.ofReal (‖restriction χ (matrix i) zero_lt_one hb (hFL.toLp F)‖ ^ 2) := by
        rw [mass, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        rfl
      _ ≤ _ := hsum
      _ = ENNReal.ofReal (2 * atlasConstant χ) * (∑ i : Orbits q, CuspTailEnergy.tailEnergy (q := q) F (matrix i) 1) +
          ∑ i : Orbits q, ENNReal.ofReal (2 * error χ i zero_lt_one hb (hFL.toLp F)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (2 * atlasConstant χ) * ENNReal.ofReal (‖gradient (character χ) (norm_character χ) φ‖ ^ 2) +
          ∑ i : Orbits q, ENNReal.ofReal (2 * error χ i zero_lt_one hb (hFL.toLp F)) :=
        add_le_add (mul_le_mul' le_rfl hE) le_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_sum_of_nonneg
          (fun i _ => mul_nonneg (by norm_num) (error_nonneg χ i zero_lt_one hb (hFL.toLp F))),
          ← Finset.mul_sum, ← ENNReal.ofReal_add (mul_nonneg hA (sq_nonneg _))
            (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => error_nonneg χ i zero_lt_one hb (hFL.toLp F))))]
        rfl
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hA (sq_nonneg _))
    (mul_nonneg (by norm_num) (meanError_nonneg χ hb _)))).mp he

/-- The inequality holds on the entire original smooth test domain, independently of seed choice. -/
theorem test_bound (χ : DirichletCharacter ℂ q) (f : NebentypusDirichletForm.TestDomain χ)
    {b : ℝ} (hb : 1 ≤ b) :
    mass χ hb f.val ≤ (2 * atlasConstant χ) *
      ‖AutomorphicDirichletForm.domainGradient (character χ) (norm_character χ) f‖ ^ 2 +
        2 * meanError χ hb f.val := by
  have h := seed_bound χ (AutomorphicDirichletForm.representative (character χ) (norm_character χ) f) hb
  rw [AutomorphicDirichletForm.value_representative] at h
  exact h

end DirichletWeylBound.CuspBandFormBound
