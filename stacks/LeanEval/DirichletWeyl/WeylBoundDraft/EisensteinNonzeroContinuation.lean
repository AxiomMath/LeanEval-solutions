module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCoefficientUniform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinNonzeroContinuation

open Complex EisensteinNonzeroQuotient EisensteinCoefficientUniform
open scoped Topology

/-- The genuine signed Fourier series, with its zero mode explicitly removed. -/
def nonzeroPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑' n : ℤ, nonzeroTerm χ n s p

/-- Absolute convergence holds for every positive height on the larger half-plane. -/
theorem summable_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) {p : ℝ × ℝ} (hp : 0 < p.2) :
    Summable (fun n : ℤ => ‖nonzeroTerm χ n s p‖) := by
  obtain ⟨M,hM,hbound⟩ := compact_majorant χ (isCompact_singleton (x := s))
    (by simpa using hs) hp (le_refl p.2)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
    hbound n s (Set.mem_singleton s) p.1 p.2 ⟨le_rfl,le_rfl⟩) hM

/-- Uniform convergence on a compact spectral set and a full horizontal band. -/
theorem uniform_on_band {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : ∀ s∈K, 1/2 < s.re)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    TendstoUniformlyOn (fun t : Finset ℤ => fun v : ℂ × (ℝ × ℝ) =>
      ∑ n ∈ t, nonzeroTerm χ n v.1 v.2)
      (fun v => nonzeroPart χ v.1 v.2) Filter.atTop
      {v : ℂ × (ℝ × ℝ) | v.1∈K ∧ v.2.2∈Set.Icc a b} := by
  obtain ⟨M,hM,hbound⟩ := compact_majorant χ hK hKs ha hab
  exact tendstoUniformlyOn_tsum hM (fun n v hv => hbound n v.1 hv.1 v.2.1 v.2.2 hv.2)

theorem locally_uniform_spectral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    SummableLocallyUniformlyOn (fun n : ℤ => fun s : ℂ => nonzeroTerm χ n s p)
      spectralDomain := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_spectralDomain
  intro K hKs hK
  obtain ⟨M,hM,hbound⟩ := compact_majorant χ hK (fun s hs => hKs hs) hp (le_refl p.2)
  exact ⟨M,hM,fun n s hs => hbound n s hs p.1 p.2 ⟨le_rfl,le_rfl⟩⟩

theorem differentiableAt_nonzeroTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) {s : ℂ} (hs : s ∈ spectralDomain) {p : ℝ × ℝ} (hp : 0 < p.2) :
    DifferentiableAt ℂ (fun u => nonzeroTerm χ n u p) s := by
  by_cases hn : n = 0
  · simp only [nonzeroTerm,hn,ite_true]
    exact differentiableAt_const _
  · simp only [nonzeroTerm,ite_eq_right hn]
    exact ((analyticOnNhd_coefficientExtension χ hn hp s hs).differentiableAt).mul_const _

/-- Holomorphy is proved for the actual infinite sum, not just for its coefficients. -/
theorem analyticOnNhd_nonzeroPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    AnalyticOnNhd ℂ (fun s => nonzeroPart χ s p) spectralDomain := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_spectralDomain
  exact (locally_uniform_spectral χ hp).differentiableOn isOpen_spectralDomain
    (fun n _s hs => differentiableAt_nonzeroTerm χ n hs hp)

/-- Each coefficient is continuous as a function of positive height. -/
theorem continuousOn_coefficient_height {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {n : ℤ} (hn : n ≠ 0) (s : ℂ) :
    ContinuousOn (fun y : ℝ => coefficientExtension χ n y s) (Set.Ioi 0) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold coefficientExtension
  apply ContinuousOn.mul _ continuousOn_const
  apply ContinuousOn.mul
  · exact continuousOn_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn
  · apply (BesselK.differentiableOn_K_x (s-1/2)).continuousOn.comp
      (show ContinuousOn (fun y : ℝ => 2*Real.pi*|(n : ℝ)| * y) (Set.Ioi 0) by fun_prop)
    intro y hy
    change 0 < 2*Real.pi*|(n : ℝ)| * y
    exact mul_pos (by positivity) hy

/-- The open spatial domain in real coordinates. -/
def spatialDomain : Set (ℝ × ℝ) := {p | 0 < p.2}

theorem isOpen_spatialDomain : IsOpen spatialDomain :=
  isOpen_lt continuous_const continuous_snd

theorem continuousOn_nonzeroTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) (s : ℂ) : ContinuousOn (nonzeroTerm χ n s) spatialDomain := by
  change ContinuousOn (fun p => nonzeroTerm χ n s p) spatialDomain
  by_cases hn : n = 0
  · simp only [nonzeroTerm,hn,ite_true]
    exact continuousOn_const
  · simp only [nonzeroTerm,ite_eq_right hn]
    exact ((continuousOn_coefficient_height χ hn s).comp continuous_snd.continuousOn
      (fun _ h => h)).mul (PoincareFourier.continuous_phase.comp
        (continuous_const.mul continuous_fst)).continuousOn

/-- Positive heights on a spatial compact set have a common positive lower bound. -/
theorem compact_spatial_majorant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ spatialDomain) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ n p, p∈K → ‖nonzeroTerm χ n s p‖ ≤ M n := by
  by_cases hne : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨r,hr,hmax⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
    change ∀ v∈K, p.2 ≤ v.2 at hmin
    change ∀ v∈K, v.2 ≤ r.2 at hmax
    obtain ⟨M,hM,hbound⟩ := compact_majorant χ (isCompact_singleton (x := s))
      (by simpa using hs) (hKs hp) (hmin r hr)
    exact ⟨M,hM,fun n v hv => hbound n s (Set.mem_singleton s) v.1 v.2 ⟨hmin v hv,hmax v hv⟩⟩
  · exact ⟨fun _ => 0,summable_zero,fun _ p hp => (hne ⟨p,hp⟩).elim⟩

theorem locally_uniform_spatial {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) :
    SummableLocallyUniformlyOn (fun n : ℤ => nonzeroTerm χ n s) spatialDomain := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_spatialDomain
  intro K hKs hK
  exact compact_spatial_majorant χ hs hK hKs

/-- Joint continuity in both real spatial coordinates at every allowed spectral parameter. -/
theorem continuousOn_nonzeroPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) : ContinuousOn (nonzeroPart χ s) spatialDomain := by
  apply ((hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (locally_uniform_spatial χ hs).hasSumLocallyUniformlyOn)).continuousOn
  exact Filter.Frequently.of_forall (fun t => continuousOn_finsetSum t
    (fun n _ => continuousOn_nonzeroTerm χ n s))

/-- The actual nonzero sum has horizontal period one. -/
theorem periodic_nonzeroPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (y : ℝ) : Function.Periodic (fun x : ℝ => nonzeroPart χ s (x,y)) 1 := by
  intro x
  apply tsum_congr
  intro n
  simp only [nonzeroTerm]
  split_ifs
  · rfl
  · congr 1
    rw [mul_add,mul_one,PoincareFourier.phase_add,PoincareFourier.phase_int,mul_one]

end DirichletWeylBound.EisensteinNonzeroContinuation
