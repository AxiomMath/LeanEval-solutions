module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinContinuedLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCriticalDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinCriticalLine

open Complex EisensteinCoefficientUniform EisensteinNonzeroContinuation EisensteinNonzeroQuotient
open EisensteinContinuation EisensteinRegularizedContinuation EisensteinContinuedLaplacian
open EisensteinFrequencyAmplitude EisensteinSpatialKernel EisensteinCriticalDomain
open scoped Topology

theorem differentiableAt_prefactor_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s∈goodDomain χ) : DifferentiableAt ℂ (prefactor χ) s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s := (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have hpiPow : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ)^u) s := differentiableAt_id.const_cpow (.inl hpi)
  have hpre : DifferentiableAt ℂ (fun u : ℂ => 2*(Real.pi : ℂ)^u/Gamma u) s := by
    simpa only [div_eq_mul_inv] using! (hpiPow.const_mul 2).mul (differentiable_one_div_Gamma s)
  exact (hpre.mul (htwo.neg.const_cpow (.inl hq))).div (differentiableAt_denominator χ hs) hs.2.2.2

theorem continuousOn_prefactor_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ContinuousOn (prefactor χ) (goodDomain χ) :=
  fun _s hs => (differentiableAt_prefactor_good χ hs).continuousAt.continuousWithinAt

/-- The good domain contains the previous domain of continuation. -/
theorem continuationDomain_subset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    continuationDomain ⊆ goodDomain χ := by
  intro s hs
  refine ⟨by linarith [hs.1],hs.2,.inr ?_,denominator_ne_zero χ hs.1⟩
  intro h
  have he := congrArg Complex.re h
  simp at he
  linarith [hs.1]

/-- The existing Fourier expression is holomorphic throughout the larger good domain. -/
theorem differentiableAt_nonzeroTerm_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) {s : ℂ} (hs : s∈goodDomain χ) {p : Plane} (hp : 0 < p.2) :
    DifferentiableAt ℂ (fun u => nonzeroTerm χ n u p) s := by
  by_cases hn : n = 0
  · simp only [nonzeroTerm,hn,ite_true]
    exact differentiableAt_const _
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hnC : ((|(n : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hnR
  have harg : 0 < 2*Real.pi*|(n : ℝ)| * p.2 := by positivity
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s := (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have hpoly := (differentiableAt_divisorPolynomial (χ^2) n (2*s)).comp s htwo
  have hexp : DifferentiableAt ℂ (fun u : ℂ => u-1/2) s := differentiableAt_id.sub_const _
  have hpow := hexp.const_cpow (.inl hnC)
  have hK := (BesselK.differentiable_K_order harg (s-1/2)).comp s hexp
  have h := ((((differentiableAt_prefactor_good χ hs).mul hpoly).mul hpow).mul_const
    (Real.sqrt p.2 : ℂ)).mul hK |>.mul_const (PoincareFourier.phase ((n : ℝ)*p.1))
  convert! h using 1
  funext u
  simp only [nonzeroTerm,ite_eq_right hn,coefficientExtension_factor]
  rfl

/-- The actual Fourier series converges locally uniformly across each allowed critical point. -/
theorem locally_uniform_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : Plane} (hp : 0 < p.2) :
    SummableLocallyUniformlyOn (fun n : ℤ => fun s : ℂ => nonzeroTerm χ n s p) (goodDomain χ) := by
  apply SummableLocallyUniformlyOn_of_locally_bounded (isOpen_goodDomain χ)
  intro K hKs hK
  obtain ⟨M,hM,hbound⟩ := EisensteinFourierJetBounds.compact_majorant χ hK
    ((continuousOn_prefactor_good χ).mono hKs) (b := p.2) hp
  refine ⟨M,hM,?_⟩
  intro n s hs
  rw [← EisensteinFourierJetBounds.termJet_zero_eq χ n s p hp]
  exact hbound n s hs p ⟨le_rfl,le_rfl⟩ 0

theorem analyticOnNhd_nonzeroPart_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : Plane} (hp : 0 < p.2) :
    AnalyticOnNhd ℂ (fun s => nonzeroPart χ s p) (goodDomain χ) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_goodDomain χ)
  exact (locally_uniform_good χ hp).differentiableOn (isOpen_goodDomain χ)
    (fun n _s hs => differentiableAt_nonzeroTerm_good χ n hs hp)

/-- Nonquadratic data annihilate the entire secondary factor as a function, including at one half. -/
theorem scatteringFactor_nonquadratic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2 ≠ 1) : scatteringFactor χ = fun _ => 0 := by
  funext s
  simp [scatteringFactor,EisensteinScattering.squareIndicator,hχ]

theorem differentiableAt_scatteringFactor_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s∈goodDomain χ) : DifferentiableAt ℂ (scatteringFactor χ) s := by
  by_cases hχ : χ^2 = 1
  swap
  · rw [scatteringFactor_nonquadratic χ hχ]
    exact differentiableAt_const _
  have hhalf : s ≠ 1/2 := hs.2.2.1.resolve_left (by simp [hχ])
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s := (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hqpow := htwo.const_cpow (.inl hq)
  have hgamma : DifferentiableAt ℂ (fun u : ℂ => Gamma (u-1/2)) s := by
    apply (differentiableAt_Gamma (s-1/2) ?_).comp s (differentiableAt_id.sub_const _)
    intro m hm
    by_cases hm0 : m = 0
    · apply hhalf
      apply sub_eq_zero.mp
      simpa [hm0] using hm
    · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have he := congrArg Complex.re hm
      simp at he
      linarith [hs.1]
  have hpre : DifferentiableAt ℂ
      (fun u : ℂ => (Real.sqrt Real.pi : ℂ)*Gamma (u-1/2)/Gamma u) s := by
    simpa only [div_eq_mul_inv] using! (hgamma.const_mul _).mul (differentiable_one_div_Gamma s)
  have hne : 2*s ≠ 1 := by intro h; apply hhalf; linear_combination h/2
  have hL := (DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ q) (2*s) (.inl hne)).comp s htwo
  exact ((hpre.const_mul _).mul ((differentiableAt_const _).div hqpow
    (Complex.cpow_ne_zero_iff.mpr (.inl hq)))).div hL (by simpa [hχ] using hs.2.2.2)

theorem differentiableAt_constantTerm_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s∈goodDomain χ) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℂ (fun u => constantTerm χ u y) s := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz : 2*s-1 ≠ 1 := by intro h; apply hs.2.1; linear_combination h/2
  have harg : DifferentiableAt ℂ (fun u : ℂ => 2*u-1) s :=
    ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).sub_const _
  exact (differentiableAt_id.const_cpow (.inl hyC)).add
    (((differentiableAt_scatteringFactor_good χ hs).mul
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (.inl hyC))).mul
        ((differentiableAt_riemannZeta hz).comp s harg))

/-- The full genuine Fourier continuation is holomorphic across every allowed critical point. -/
theorem analyticOnNhd_continuedE_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : Plane} (hp : 0 < p.2) :
    AnalyticOnNhd ℂ (fun s => continuedE χ s p) (goodDomain χ) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_goodDomain χ)
  intro s hs
  exact ((differentiableAt_constantTerm_good χ hs hp).add
    ((analyticOnNhd_nonzeroPart_good χ hp s hs).differentiableAt)).differentiableWithinAt

/-- Polynomial-exponential majorants hold for all spatial derivatives throughout spectral compact sets. -/
theorem compact_jet_majorant_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ goodDomain χ) {a b : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, ∀ n : ℤ, ∀ s∈K, ∀ p : Plane,
      p.2∈Set.Icc a b → ∀ j : Fin 6,
      ‖EisensteinFourierJetBounds.termJet χ n s j p‖ ≤
        D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|) :=
  EisensteinFourierJetBounds.compact_jet_bound χ hK ((continuousOn_prefactor_good χ).mono hKs) ha

/-- Every actual spatial derivative series converges uniformly on each compact spectral band. -/
theorem uniform_jet_on_band {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ goodDomain χ) {a b : ℝ} (ha : 0 < a)
    (j : Fin 6) :
    TendstoUniformlyOn (fun t : Finset ℤ => fun v : ℂ × Plane =>
      ∑ n ∈ t, EisensteinFourierJetBounds.termJet χ n v.1 j v.2)
      (fun v => sumJet χ v.1 j v.2) Filter.atTop {v : ℂ × Plane | v.1∈K ∧ v.2.2∈Set.Icc a b} := by
  obtain ⟨M,hM,hbound⟩ := EisensteinFourierJetBounds.compact_majorant χ hK
    ((continuousOn_prefactor_good χ).mono hKs) ha
  exact tendstoUniformlyOn_tsum hM (fun n v hv => hbound n v.1 hv.1 v.2 hv.2 j)

/-- This is the same function as on the old domain; its analyticity now includes an open critical neighborhood. -/
theorem analyticAt_criticalPoint {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (ht : t ≠ 0 ∨ χ^2 ≠ 1) {p : Plane} (hp : 0 < p.2) :
    AnalyticAt ℂ (fun s => continuedE χ s p) (criticalPoint t) :=
  analyticOnNhd_continuedE_good χ hp _ (criticalPoint_mem χ t ht)

/-- A crossing ball is connected and contains a right-half-plane point where old automorphy applies. -/
theorem automorphy_on_critical_ball {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {r : ℝ} (hr : 0 < r) (hball : Metric.ball (criticalPoint t) r ⊆ goodDomain χ)
    (g : CongruenceSubgroup.Gamma0 q) (z : UpperHalfPlane) :
    Set.EqOn (fun s => continuedE χ s ((g.val • z).re,(g.val • z).im))
      (fun s => KloostermanCosets.nebentypus χ g*continuedE χ s (z.re,z.im))
      (Metric.ball (criticalPoint t) r) := by
  let w : ℂ := criticalPoint t+(r/2 : ℝ)
  have hw : w∈Metric.ball (criticalPoint t) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : w-criticalPoint t = (r/2 : ℝ) := by dsimp [w]; ring
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have hwright : 1/2 < w.re := by dsimp [w]; simp; linarith
  have hwdom : w∈continuationDomain := ⟨hwright,(hball hw).2.1⟩
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    ((analyticOnNhd_continuedE_good χ (p := ((g.val • z).re,(g.val • z).im)) (g.val • z).im_pos).mono hball)
    (AnalyticOnNhd.mul analyticOnNhd_const
      ((analyticOnNhd_continuedE_good χ (p := (z.re,z.im)) z.im_pos).mono hball))
    (convex_ball (criticalPoint t) r).isPreconnected hw
  filter_upwards [isOpen_continuationDomain.mem_nhds hwdom] with u hu
  exact EisensteinRegularizedContinuation.continuedE_smul χ hu g z

theorem critical_automorphy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (ht : t ≠ 0 ∨ χ^2 ≠ 1) (g : CongruenceSubgroup.Gamma0 q) (z : UpperHalfPlane) :
    continuedE χ (criticalPoint t) ((g.val • z).re,(g.val • z).im) =
      KloostermanCosets.nebentypus χ g*continuedE χ (criticalPoint t) (z.re,z.im) := by
  obtain ⟨r,hr,hball⟩ := exists_critical_ball χ t ht
  exact automorphy_on_critical_ball χ t hr hball g z (Metric.mem_ball_self hr)

/-- The real spectral eigenvalue is literally one quarter plus t squared. -/
theorem critical_eigenvalue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (_ht : t ≠ 0 ∨ χ^2 ≠ 1) (p : Plane) (hp : 0 < p.2) :
    EisensteinLaplacian.hyperbolicLaplacian (continuedE χ (criticalPoint t)) p =
      ((1/4+t^2 : ℝ) : ℂ)*continuedE χ (criticalPoint t) p := by
  rw [continuedE_eigenvalue]
  · congr 1
    simp only [criticalPoint,ofReal_add,ofReal_div,ofReal_ofNat,ofReal_one,ofReal_pow]
    calc
      _ = 1/4-I^2*(t : ℂ)^2 := by ring
      _ = _ := by rw [I_sq]; ring
  · exact hp

end DirichletWeylBound.EisensteinCriticalLine
