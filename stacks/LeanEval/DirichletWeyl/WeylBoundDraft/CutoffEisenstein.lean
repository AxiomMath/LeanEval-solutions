module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHeightCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonholomorphicEisenstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareUnfolding
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CutoffEisenstein
open Complex MeasureTheory Filter Set PoincareSeries NonholomorphicEisenstein
open scoped Topology ComplexConjugate
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- An actual compact-height Poincare series approximating the genuine Eisenstein function. -/
def value (N : ℕ) (s : ℂ) (z : UpperHalfPlane) : ℂ :=
  PoincareSeries.series χ 0 (PositiveHeightCutoff.power N s) z

lemma term_eq (N : ℕ) (s : ℂ) (u : LeftCoset q) (z : UpperHalfPlane) :
    term χ 0 (PositiveHeightCutoff.power N s) u z =
      (PositiveHeightCutoff.cutoff N (u.out.val • z).im : ℂ)*summand χ s u z := by
  rw [term_out]
  change matrixTerm χ 0 (PositiveHeightCutoff.power N s) u.out z =
    _ * term χ 0 (heightPower s) u z
  rw [term_out]
  simp only [matrixTerm,seed,Int.cast_zero,zero_mul,Complex.exp_zero,one_mul,heightPower,
    PositiveHeightCutoff.power_eq N s (u.out.val • z).im_pos]
  ring

lemma norm_term_le (N : ℕ) (s : ℂ) (u : LeftCoset q) (z : UpperHalfPlane) :
    ‖term χ 0 (PositiveHeightCutoff.power N s) u z‖ ≤ ‖summand χ s u z‖ := by
  rw [term_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (PositiveHeightCutoff.cutoff_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (PositiveHeightCutoff.cutoff_le_one _ _)

lemma continuous_value (N : ℕ) (s : ℂ) : Continuous (value χ N s) := by
  apply PoincareSeries.continuous_series χ 0 (PositiveHeightCutoff.power N s)
    (one_div_pos.mpr (PositiveHeightCutoff.radius_pos N)) _ (PositiveHeightCutoff.continuous_power N s)
  intro y hy
  by_contra hn
  exact (not_le_of_gt hy) (PositiveHeightCutoff.support_power N s hn).1

lemma value_automorphic (N : ℕ) (s : ℂ) : PoincareUnfolding.IsAutomorphic χ (value χ N s) :=
  fun g z => PoincareSeries.series_smul χ 0 (PositiveHeightCutoff.power N s) g z

lemma tendsto_value {s : ℂ} (hs : 1<s.re) (z : UpperHalfPlane) :
    Tendsto (fun N => value χ N s z) atTop (𝓝 (eisenstein χ s z)) := by
  apply tendsto_tsum_of_dominated_convergence (summable_norm_summand χ hs z)
  · intro u
    simp only [term_eq]
    have hcut : Tendsto (fun N => (PositiveHeightCutoff.cutoff N (u.out.val • z).im : ℂ))
        atTop (𝓝 (1:ℂ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [PositiveHeightCutoff.eventually_cutoff_one (u.out.val • z).im_pos] with N hN
      exact congrArg (fun x : ℝ => (x:ℂ)) hN.symm
    simpa only [one_mul,NonholomorphicEisenstein.summand] using hcut.mul_const (summand χ s u z)
  · exact Eventually.of_forall (fun N u => norm_term_le χ N s u z)

/-- A single compact bound controls every cutoff approximation. -/
lemma compact_bound {K : Set UpperHalfPlane} (hK : IsCompact K) {s : ℂ} (hs : 1<s.re) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N z, z∈K → ‖value χ N s z‖ ≤ B := by
  obtain ⟨M,hM,hb⟩ := compact_majorant χ (hK.prod isCompact_singleton)
    (K := K ×ˢ {s}) (fun p hp => by simpa only [mem_singleton_iff.mp hp.2] using hs)
  refine ⟨max (∑' u, M u) 0,le_max_right _ _,?_⟩
  intro N z hz
  have hnorm : Summable (fun u : LeftCoset q => ‖term χ 0 (PositiveHeightCutoff.power N s) u z‖) :=
    (summable_norm_summand χ hs z).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun u => norm_term_le χ N s u z)
  apply (norm_tsum_le_tsum_norm hnorm).trans
  apply (hnorm.tsum_le_tsum (fun u => (norm_term_le χ N s u z).trans (hb u (z,s) ⟨hz,rfl⟩)) hM).trans
  exact le_max_left _ _

/-- On any genuine compact set, the actual compact approximations converge in every continuous weighted integral. -/
theorem tendsto_compact_integral {K : Set UpperHalfPlane} (hK : IsCompact K)
    (f : UpperHalfPlane → ℂ) (hf : Continuous f) {s : ℂ} (hs : 1<s.re) :
    Tendsto (fun N => ∫ z in K, f z * value χ N s z) atTop
      (𝓝 (∫ z in K, f z * eisenstein χ s z)) := by
  obtain ⟨B,hB,hbound⟩ := compact_bound χ hK hs
  apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖*B)
  · intro N
    exact (hf.mul (continuous_value χ N s)).aestronglyMeasurable
  · exact (ContinuousOn.integrableOn_compact hK hf.norm.continuousOn).mul_const B
  · intro N
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound N z hz) (norm_nonneg _)
  · exact ae_of_all _ (fun z => (tendsto_value χ hs z).const_mul (f z))

/-- The original compact Poincare seed permits dominated passage to the actual Eisenstein pairing on the full cusp strip. -/
theorem tendsto_seed_pair (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hφs : Function.support φ ⊆ Icc a b)
    {s : ℂ} (hs : 1<s.re) :
    Tendsto (fun N => ∫ z in PoincareUnfolding.cuspStrip,
      conj (PoincareSeries.seed n φ z)*value χ N s z) atTop
      (𝓝 (∫ z in PoincareUnfolding.cuspStrip,
        conj (PoincareSeries.seed n φ z)*eisenstein χ s z)) := by
  obtain ⟨B,hB,hbound⟩ := compact_bound χ (PoincareUnfolding.isCompact_compactStrip (b:=b) ha) hs
  have hi : IntegrableOn (PoincareSeries.seed n φ) PoincareUnfolding.cuspStrip := by
    have h := PoincareUnfolding.seedPair_integrable_cuspStrip n φ (fun _ => 1) hφ continuous_const ha hφs
    have he : PoincareUnfolding.seedPair n φ (fun _ => 1) = PoincareSeries.seed n φ := by
      funext z
      simp [PoincareUnfolding.seedPair]
    rw [he] at h
    exact h
  apply tendsto_integral_of_dominated_convergence (fun z => ‖PoincareSeries.seed n φ z‖*B)
  · intro N
    exact ((PoincareSeries.continuous_seed n φ hφ).star.mul (continuous_value χ N s)).aestronglyMeasurable
  · exact hi.norm.mul_const B
  · intro N
    filter_upwards [ae_restrict_mem PoincareUnfolding.measurableSet_cuspStrip] with z hz
    rw [norm_mul,norm_conj]
    by_cases hzero : φ z.im=0
    · simp [PoincareSeries.seed,hzero]
    · exact mul_le_mul_of_nonneg_left (hbound N z ⟨⟨hz.1,hz.2.le⟩,hφs hzero⟩) (norm_nonneg _)
  · exact ae_of_all _ (fun z => (tendsto_value χ hs z).const_mul (conj (PoincareSeries.seed n φ z)))

end DirichletWeylBound.CutoffEisenstein
