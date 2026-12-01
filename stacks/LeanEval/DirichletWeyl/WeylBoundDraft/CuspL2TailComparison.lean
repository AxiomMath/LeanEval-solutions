module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandFormBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspChartMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspL2TailComparison
open MeasureTheory CuspBandRestriction CuspBandFormBound CuspTailEnergy CuspChartMass
open CuspCoordinateMeasure CuspChartDomain CuspScaling CuspEndDisjointness CuspStripMeasure
open CompactQuotientL2 RationalCuspAtlas CuspidalZeroMode HyperbolicQuotient
open scoped ENNReal Pointwise
variable {q : ℕ} [NeZero q]

/-- Total unweighted cusp mass above the original threshold, for the actual equivariant class. -/
def flatMass (χ : DirichletCharacter ℂ q) (f : DomainL2 q) : ℝ≥0∞ :=
  ∑ i : Orbits q, ∫⁻ y in Set.Ici (1:ℝ), ∫⁻ x in Set.Ico (0:ℝ) 1,
    ENNReal.ofReal (‖slice (q := q) (representative χ f) (matrix i) y x‖ ^ 2)

 theorem band_upper (n : ℕ) : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The finite genuine bands exhaust every height above the original cusp threshold. -/
theorem bands_union : (⋃ n : ℕ, Set.Icc (1:ℝ) ((n:ℝ)+1)) = Set.Ici (1:ℝ) := by
  ext y
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    exact hn.1
  · intro hy
    obtain ⟨n, hn⟩ := exists_nat_ge y
    exact Set.mem_iUnion.mpr ⟨n, hy, by linarith⟩

/-- Monotone exhaustion identifies all cusp mass with the supremum of actual finite-band norms. -/
theorem flatMass_eq_iSup (χ : DirichletCharacter ℂ q) (f : DomainL2 q) :
    flatMass χ f = ⨆ n : ℕ, ENNReal.ofReal (mass χ (band_upper n) f) := by
  have hmon : Monotone (fun n : ℕ => Set.Icc (1:ℝ) ((n:ℝ)+1)) := by
    intro n m hnm
    exact Set.Icc_subset_Icc le_rfl (by exact_mod_cast Nat.succ_le_succ hnm)
  unfold flatMass
  simp_rw [← bands_union, setLIntegral_iUnion_of_directed _ hmon.directed_le]
  rw [ENNReal.finsetSum_iSup_of_monotone (fun i n m hnm => lintegral_mono_set (hmon hnm))]
  congr 1
  funext n
  rw [mass, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro i _
  exact (CuspBandMass.restriction_mass χ f (matrix i) zero_lt_one (band_upper n)).symm

/-- Actual hyperbolic tail mass is bounded by Y⁻² times the unweighted cusp mass.
No smoothness assumption or alternative quotient measure occurs in this comparison. -/
theorem quotient_tail_le (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    {Y : ℝ} (hY : 1 ≤ Y) :
    quotientTail f Y ≤ ENNReal.ofReal (1 / Y ^ 2) * flatMass χ f := by
  let F := representative χ f
  have hFm : Measurable F := measurable_representative χ f
  have hpos : 0 < Y := zero_lt_one.trans_le hY
  have he : quotientTail f Y = actualTail (q := q) F Y :=
    actualTail_congr (representative_ae_domain χ f).symm Y
  rw [he, actualTail, tail_lintegral_eq hY _ (fun g z => by
    simp only [F, representative_automorphic, norm_mul, EffectiveNebentypus.norm_character, one_mul]),
    charts, lintegral_iUnion (fun i => scaled_strip_measurable (matrix i) Y) (charts_pairwise hY),
    tsum_fintype, flatMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (∫⁻ z in (fun z : UpperHalfPlane => scaling q (matrix i) • z) '' strip Y,
    ENNReal.ofReal (‖F z‖ ^ 2)) ≤ _
  rw [← (scaling_measurePreserving (q := q) (matrix i)).setLIntegral_comp_emb
    (measurableEmbedding_const_smul (scaling q (matrix i)))]
  have hm : Measurable (fun z : UpperHalfPlane => ENNReal.ofReal (‖F (scaling q (matrix i) • z)‖ ^ 2)) :=
    ((hFm.comp (measurable_const_smul _)).norm.pow_const 2).ennreal_ofReal
  rw [strip_lintegral _ hm (zero_le_one.trans hY)]
  calc
    _ ≤ ∫⁻ y in Set.Ioi Y, ENNReal.ofReal (1 / Y ^ 2) *
        ∫⁻ x in Set.Ico (0:ℝ) 1, ENNReal.ofReal (‖slice (q := q) F (matrix i) y x‖ ^ 2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      dsimp only
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      have hyy : Y < y := hy
      exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hpos) (by nlinarith)
    _ = ENNReal.ofReal (1 / Y ^ 2) * (∫⁻ y in Set.Ioi Y,
        ∫⁻ x in Set.Ico (0:ℝ) 1, ENNReal.ofReal (‖slice (q := q) F (matrix i) y x‖ ^ 2)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set (fun y hy => hY.trans hy.le))

end DirichletWeylBound.CuspL2TailComparison
