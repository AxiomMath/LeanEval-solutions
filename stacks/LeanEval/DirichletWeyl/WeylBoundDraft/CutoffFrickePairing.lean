module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CutoffPoincarePairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickePoincareSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CutoffFrickePairing
open Complex MeasureTheory Set Filter PoincareUnfolding PoincareDomainL2 PositiveHeightCutoff
open scoped Topology ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The original compact-height opposite-character approximation, pulled by the actual Fricke action. -/
def value (N : ℕ) (s : ℂ) (z : UpperHalfPlane) : ℂ :=
  CutoffEisenstein.value (χ⁻¹) N s (FrickeMatrix.W q • z)

lemma continuous_value (N : ℕ) (s : ℂ) : Continuous (value χ N s) :=
  (CutoffEisenstein.continuous_value (χ⁻¹) N s).comp (continuous_const_smul (FrickeMatrix.W q))

lemma value_automorphic (N : ℕ) (s : ℂ) : IsAutomorphic χ (value χ N s) :=
  FrickeEisensteinPairing.pull_automorphic χ (CutoffEisenstein.value_automorphic (χ⁻¹) N s)

lemma operator_value_ae (N : ℕ) (s : ℂ) :
    OriginalFricke.operator (χ⁻¹)
      (PoincareDomainL2.value (χ⁻¹) 0 (power N s) (continuous_power N s)
        (one_div_pos.mpr (radius_pos N)) (support_power N s)) =ᵐ[volume.restrict (HyperbolicQuotient.gamma0Domain q)]
      value χ N s := by
  have hr := OriginalFrickePoincareSupport.representative_ae (χ⁻¹) 0 (power N s)
    (continuous_power N s) (one_div_pos.mpr (radius_pos N)) (support_power N s)
  simp only [inv_inv] at hr
  exact (CuspidalZeroMode.representative_ae_domain χ _).symm.trans
    (hr.filter_mono (ae_mono Measure.restrict_le_self))

/-- Exact Hilbert adjunction and genuine seed unfolding for Wq(Pn). -/
theorem inner_eq_seed_pair (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) (N : ℕ) (s : ℂ) :
    inner ℂ (OriginalFricke.operator χ (PoincareDomainL2.value χ n φ hφ ha hs))
      (PoincareDomainL2.value (χ⁻¹) 0 (power N s) (continuous_power N s)
        (one_div_pos.mpr (radius_pos N)) (support_power N s)) =
      ∫ z in cuspStrip, conj (PoincareSeries.seed n φ z)*value χ N s z := by
  rw [OriginalFricke.inner_adjoint]
  have hi := seedPair_integrable_cuspStrip n φ (value χ N s) hφ (continuous_value χ N s) ha hs
  have he := congrArg conj (poincare_unfold_cuspStrip χ n φ (value χ N s)
    (value_automorphic χ N s) hi)
  rw [←integral_conj,←integral_conj] at he
  simp only [map_mul,starRingEnd_self_apply,seedPair] at he
  rw [L2.inner_def]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [PoincareDomainL2.value_ae χ n φ hφ ha hs,operator_value_ae χ N s] with z hf he
  rw [RCLike.inner_apply,hf,he]
  exact mul_comm _ _

/-- Genuine compact-image domination of the Fricke cutoff approximations. -/
theorem tendsto_seed_pair (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hφs : Function.support φ ⊆ Icc a b)
    {s : ℂ} (hs : 1<s.re) :
    Tendsto (fun N => ∫ z in cuspStrip, conj (PoincareSeries.seed n φ z)*value χ N s z) atTop
      (𝓝 (FrickeEisensteinPairing.pair χ n φ s)) := by
  obtain ⟨B,hB,hbound⟩ := CutoffEisenstein.compact_bound (χ⁻¹)
    ((isCompact_compactStrip (b:=b) ha).image (continuous_const_smul (FrickeMatrix.W q))) hs
  unfold FrickeEisensteinPairing.pair
  apply tendsto_integral_of_dominated_convergence (fun z => ‖PoincareSeries.seed n φ z‖*B)
  · intro N
    exact ((PoincareSeries.continuous_seed n φ hφ).star.mul (continuous_value χ N s)).aestronglyMeasurable
  · exact (ContinuedEisensteinCompact.integrable_seed n φ hφ ha hφs).norm.mul_const B
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_cuspStrip] with z hz
    rw [norm_mul,norm_conj]
    by_cases hzero : φ z.im=0
    · simp [PoincareSeries.seed,hzero]
    · exact mul_le_mul_of_nonneg_left (hbound N (FrickeMatrix.W q • z)
        ⟨z,⟨⟨hz.1,hz.2.le⟩,hφs hzero⟩,rfl⟩) (norm_nonneg _)
  · apply ae_of_all
    intro z
    have h := (CutoffEisenstein.tendsto_value (χ⁻¹) hs (FrickeMatrix.W q • z)).const_mul
      (conj (PoincareSeries.seed n φ z))
    simpa only [value,FrickeEisensteinContinuation.value,
      EisensteinRegularizedContinuation.continuedE_eq_eisenstein_upper (χ⁻¹) hs] using h

end DirichletWeylBound.CutoffFrickePairing
