module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinBareFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCentralRegularization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinCentralContinuation

open Complex EisensteinSpatialKernel EisensteinBareFourier EisensteinCentralRegularization
open EisensteinContinuation EisensteinCoefficientUniform EisensteinContinuedLaplacian
open scoped Topology

/-- The genuine quadratic central continuation, with both singular scalar factors canceled. -/
def centralE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Plane) : ℂ :=
  (p.2 : ℂ)^s+centralScattering q s*(p.2 : ℂ)^(1-s)+centralPrefactor q s*barePart χ s p

/-- Agreement is proved from the exact reciprocal-L and Gamma cancellation identities. -/
theorem centralE_eq_continuedE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) {s : ℂ} (hs : s ≠ 1/2) {p : Plane} (hp : 0 < p.2) :
    centralE χ s p = continuedE χ s p := by
  rw [centralE,continuedE,constantTerm,centralPrefactor_eq χ hχ hs,
    centralScattering_eq χ hχ hs,nonzeroPart_eq_prefactor_mul χ s hp]
  ring

theorem analyticOnNhd_centralE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : Plane} (hp : 0 < p.2) :
    AnalyticOnNhd ℂ (fun s => centralE χ s p) (centralDomain q) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_centralDomain q)
  intro s hs
  have hyC : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact (((differentiableAt_id.const_cpow (.inl hyC)).add
    ((differentiableAt_centralScattering hs).mul
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (.inl hyC)))).add
        ((differentiableAt_centralPrefactor hs).mul
          (analytic_barePart χ hp s (Set.mem_univ _)).differentiableAt)).differentiableWithinAt

/-- In particular this is actual holomorphy at the formerly excluded quadratic central point. -/
theorem analyticAt_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : Plane} (hp : 0 < p.2) : AnalyticAt ℂ (fun s => centralE χ s p) (1/2) :=
  analyticOnNhd_centralE χ hp _ (half_mem_centralDomain q)

/-- The regularized value is determined by the analytic formula, not assigned arbitrarily. -/
theorem centralE_half_eq_linearFamily {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    centralE χ (1/2) = linearFamily χ (1/2) 1 (centralScattering q (1/2)) 0 := by
  funext p
  simp only [centralE,centralPrefactor_half,linearFamily,BesselKSpatialJets.heightPower,zero_mul,one_mul,add_zero]

theorem contDiffOn_centralE_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ContDiffOn ℝ 2 (centralE χ (1/2)) {p : Plane | 0 < p.2} := by
  rw [centralE_half_eq_linearFamily]
  exact contDiffOn_linearFamily χ _ _ _ _

/-- The literal real-coordinate Laplacian at the quadratic center has eigenvalue one quarter. -/
theorem centralE_half_eigenvalue {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : Plane) (hp : 0 < p.2) :
    EisensteinLaplacian.hyperbolicLaplacian (centralE χ (1/2)) p = (1/4 : ℂ)*centralE χ (1/2) p := by
  rw [centralE_half_eq_linearFamily,linearFamily_eigenvalue χ _ _ _ _ p hp]
  norm_num

/-- The local regularized Fourier summands, including their six spatial jets. -/
def centralJet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ)
    (j : Fin 6) (p : Plane) : ℂ := centralPrefactor q s*bareJet χ n s j p

theorem compact_centralJet_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ centralDomain q) {a b : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, ∀ n : ℤ, ∀ s∈K, ∀ p : Plane,
      p.2∈Set.Icc a b → ∀ j : Fin 6,
      ‖centralJet χ n s j p‖ ≤ D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|) := by
  obtain ⟨D,hD,k,hbound⟩ := compact_bareJet_bound χ hK (b := b) ha
  obtain ⟨C,hC⟩ := hK.bddAbove_image (show ContinuousOn (fun s => ‖centralPrefactor q s‖) K from
    fun s hs => (differentiableAt_centralPrefactor (hKs hs)).continuousAt.norm.continuousWithinAt)
  refine ⟨max C 1*D,by positivity,k,?_⟩
  intro n s hs p hp j
  rw [centralJet,norm_mul]
  calc
    _ ≤ max C 1*(D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) :=
      mul_le_mul ((hC ⟨s,hs,rfl⟩).trans (le_max_left _ _)) (hbound n s hs p hp j)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem uniform_centralJet_on_band {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ centralDomain q) {a b : ℝ} (ha : 0 < a)
    (j : Fin 6) :
    TendstoUniformlyOn (fun t : Finset ℤ => fun v : ℂ × Plane =>
      ∑ n ∈ t, centralJet χ n v.1 j v.2)
      (fun v => ∑' n, centralJet χ n v.1 j v.2) Filter.atTop
        {v : ℂ × Plane | v.1∈K ∧ v.2.2∈Set.Icc a b} := by
  obtain ⟨D,hD,k,hbound⟩ := compact_centralJet_bound χ hK hKs (b := b) ha
  have hM : Summable (fun n : ℤ => D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) := by
    simpa only [mul_assoc] using (BesselKFourierDecay.summable_int_pow_mul_exp k
      (by positivity : 0 < Real.pi*a)).mul_left D
  exact tendstoUniformlyOn_tsum hM (fun n v hv => hbound n v.1 hv.1 v.2 hv.2 j)

/-- The regularized analytic expression inherits automorphy on a whole crossing neighborhood. -/
theorem automorphy_on_central_ball {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) {r : ℝ} (hr : 0 < r) (hball : Metric.ball (1/2 : ℂ) r ⊆ centralDomain q)
    (g : CongruenceSubgroup.Gamma0 q) (z : UpperHalfPlane) :
    Set.EqOn (fun s => centralE χ s ((g.val • z).re,(g.val • z).im))
      (fun s => KloostermanCosets.nebentypus χ g*centralE χ s (z.re,z.im))
      (Metric.ball (1/2 : ℂ) r) := by
  let w : ℂ := 1/2+(r/2 : ℝ)
  have hw : w∈Metric.ball (1/2 : ℂ) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : w-1/2 = (r/2 : ℝ) := by dsimp [w]; ring
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have hwright : 1/2 < w.re := by dsimp [w]; simp; linarith
  have hwdom : w∈continuationDomain := ⟨hwright,(hball hw).2.1⟩
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    ((analyticOnNhd_centralE χ (p := ((g.val • z).re,(g.val • z).im)) (g.val • z).im_pos).mono hball)
    (AnalyticOnNhd.mul analyticOnNhd_const
      ((analyticOnNhd_centralE χ (p := (z.re,z.im)) z.im_pos).mono hball))
    (convex_ball (1/2 : ℂ) r).isPreconnected hw
  filter_upwards [isOpen_continuationDomain.mem_nhds hwdom] with u hu
  have hhalf : u ≠ 1/2 := by
    intro he
    have hr := hu.1
    rw [he] at hr
    norm_num at hr
  rw [centralE_eq_continuedE χ hχ hhalf (g.val • z).im_pos,
    centralE_eq_continuedE χ hχ hhalf z.im_pos]
  exact EisensteinRegularizedContinuation.continuedE_smul χ hu g z

theorem centralE_half_automorphy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) (g : CongruenceSubgroup.Gamma0 q) (z : UpperHalfPlane) :
    centralE χ (1/2) ((g.val • z).re,(g.val • z).im) =
      KloostermanCosets.nebentypus χ g*centralE χ (1/2) (z.re,z.im) := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (isOpen_centralDomain q) _ (half_mem_centralDomain q)
  exact automorphy_on_central_ball χ hχ hr hball g z (Metric.mem_ball_self hr)

/-- Euler's totient product evaluates the genuine principal-L residue. -/
theorem regularL_half_totient (q : ℕ) [NeZero q] :
    regularL q (1/2) = (q.totient : ℂ)/(q : ℂ) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h : (q.totient : ℂ) = (q : ℂ)*∏ p∈q.primeFactors, (1-(p : ℂ)⁻¹) := by
    have hh := congrArg (fun x : ℚ => (x : ℂ)) (Nat.totient_eq_mul_prod_factors q)
    push_cast at hh
    exact hh
  simp only [regularL,show (2 : ℂ)*(1/2)=1 by norm_num,DirichletCharacter.LFunctionTrivChar₁,
    Function.update_self]
  apply (eq_div_iff hq).mpr
  simpa only [mul_comm] using h.symm

/-- The secondary central coefficient equals minus one with the exact level normalization. -/
theorem centralScattering_half (q : ℕ) [NeZero q] : centralScattering q (1/2) = -1 := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hphi : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  norm_num [centralScattering,regularL_half_totient,Gamma_one_half_eq,riemannZeta_zero]
  field_simp
  simp_all
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

/-- The value zero is a consequence of the analytic cancellation, never a chosen patch. -/
theorem centralE_half_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : Plane) :
    centralE χ (1/2) p = 0 := by
  simp only [centralE,centralPrefactor_half,centralScattering_half,zero_mul,add_zero]
  norm_num

end DirichletWeylBound.EisensteinCentralContinuation
