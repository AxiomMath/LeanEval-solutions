module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicLaplacianTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaDomainPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.SubgroupCutoffGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.CutoffJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTileUniformPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantVector
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib

set_option maxSynthPendingDepth 3

/-!
# A smooth automorphic eigenfunction with rapidly decaying jets lies in the domain of `Δ`

Criterion used by `POS.twistL2_laplacian` (and usable for `Mop_laplacian_smooth`): if an `L²` class `g` (level `N`,
trivial character) has a smooth `Γ₀(N)`-invariant representative `F` with `Δ F = lam F` such that `F` and its
hyperbolic gradient `y ‖∇F‖` decay exponentially at every cusp, then `g ∈ dom Δ` and `Δ g = lam g`.

Proof plan (closed-graph argument): `Δ` is closed (`AutomorphicLaplacian.isClosed`); the modular-height cutoffs
`c_Y F` (`ModularHeightCutoffCore.cutoff`, compact support modulo `Γ₀(N)`) are Poincaré-series tests
(`AutomorphicLaplacianTests.test_domain`) with `Δ(c_Y F) = c_Y Δ F + 2 y² ∇c_Y·∇F + (Δ c_Y) F`; the last two terms are
supported where `Im σz ≥ Y` and tend to `0` in `L²` by the cusp decay, so `c_Y F → F`, `Δ (c_Y F) → lam F` in `L²`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup
open HyperbolicQuotient EffectiveNebentypus AutomorphicLaplacian CompactQuotientL2 CompactQuotientGreen
open WeightedGradientL2 WeightedCompactPoincare
open scoped ContDiff Topology


section Helpers
variable {N : ℕ} [NeZero N]

/-- A continuous function with cusp decay is bounded on the domain of a finite-index subgroup. -/
lemma bound_on_subgroupDomain (H : Subgroup EffectiveModular) [H.FiniteIndex] (h : ℍ → ℂ)
    (hc : Continuous h) (hd : TernaryThetaDomainPairing.AllCuspDecay h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ subgroupDomain H, ‖h z‖ ≤ B := by
  haveI : Finite (EffectiveModular ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  letI := Fintype.ofFinite (EffectiveModular ⧸ H)
  have hi (i : EffectiveModular ⧸ H) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ w ∈ ModularGroup.fd, ‖h ((Quotient.out i)⁻¹ • w)‖ ≤ B := by
    obtain ⟨s, hs⟩ := effectiveProjection_surjective ((Quotient.out i)⁻¹)
    obtain ⟨A, hA, b, hb, Y, hY⟩ := hd s
    obtain ⟨B, hB, hbd⟩ := FiniteTileUniformPairing.tile_bound (P := Unit) h hc (fun _ _ => (1 : ℝ))
      Set.univ (fun K _ => ⟨1, zero_le_one, fun _ _ _ _ => le_refl _⟩) s hA hb zero_le_one 0 hY
      (fun z _ _ _ _ => by simp)
    refine ⟨B, hB, fun w hw => ?_⟩
    have := hbd w hw () (Set.mem_univ _)
    rw [← hs, effectiveProjection_smul]
    simpa using this
  choose B hB hb using hi
  refine ⟨∑ i, B i, Finset.sum_nonneg (fun i _ => hB i), ?_⟩
  intro z hz
  obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
  exact (hb i w (ModularGroup.fdo_subset_fd hw)).trans
    (Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ i))

instance : IsFiniteMeasure (volume.restrict (gamma0Domain N)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (gamma0Domain_finite_positive_volume N).2⟩

lemma memLp_of_bound {h : ℍ → ℂ} (hc : AEStronglyMeasurable h (volume.restrict (gamma0Domain N)))
    {B : ℝ} (hB : ∀ z ∈ gamma0Domain N, ‖h z‖ ≤ B) :
    MemLp h 2 (volume.restrict (gamma0Domain N)) :=
  MemLp.of_bound hc B ((ae_restrict_iff' (measurableSet_gamma0Domain N)).mpr (Filter.Eventually.of_forall hB))

/-- Dominated convergence in `L²` of a finite measure: uniformly bounded, pointwise convergent sequences. -/
lemma tendsto_toLp_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : ℕ → α → ℂ) (g : α → ℂ) (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ) (B : ℝ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ B)
    (hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (𝓝 (g x))) :
    Filter.Tendsto (fun n => (hf n).toLp (f n)) Filter.atTop (𝓝 (hg.toLp g)) := by
  have hconst : MemLp (fun _ : α => (B : ℂ)) 2 μ := memLp_const _
  have hui : UnifIntegrable f 2 μ := by
    refine (unifIntegrable_const (ι := ℕ) (by norm_num) (by simp) hconst).ae_mono
      (fun n => (hf n).aestronglyMeasurable) fun n => ?_
    filter_upwards [hb n] with x hx
    rw [enorm_le_iff_norm_le]
    simpa using hx.trans (le_abs_self B)
  have h1 := tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by simp)
    (fun n => (hf n).aestronglyMeasurable) hg hui hlim
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine h1.congr fun n => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((hf n).toLp (f n)) (hg.toLp g), (hf n).coeFn_toLp, hg.coeFn_toLp]
    with x h2 h3 h4
  simp [h2, h3, h4]


/-- Closed-graph criterion for the automorphic Laplacian. -/
lemma mem_domain_of_approx (ρ : effectiveGamma0 N →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1) (g h : DomainL2 N)
    (u : ℕ → Domain ρ hρ)
    (hu : Filter.Tendsto (fun n => ((u n : Domain ρ hρ) : DomainL2 N)) Filter.atTop (𝓝 g))
    (hLu : Filter.Tendsto (fun n => laplacian ρ hρ (u n)) Filter.atTop (𝓝 h)) :
    ∃ hd : g ∈ Domain ρ hρ, laplacian ρ hρ ⟨g, hd⟩ = h := by
  have hcl := isClosed ρ hρ
  have hmem : (g, h) ∈ ((laplacian ρ hρ).graph : Set (DomainL2 N × DomainL2 N)) :=
    hcl.mem_of_tendsto (hu.prodMk_nhds hLu) (Filter.Eventually.of_forall fun n =>
      (LinearPMap.mem_graph (laplacian ρ hρ) (u n)))
  obtain ⟨x, hx⟩ := (LinearPMap.mem_graph_iff _).mp hmem
  simp only [Prod.mk.injEq] at hx
  obtain ⟨h1, h2⟩ := hx
  subst h1
  exact ⟨x.2, h2⟩

lemma character_one_apply (g : effectiveGamma0 N) : character (1 : DirichletCharacter ℂ N) g = 1 :=
  QuadraticConstantVector.character_one 1 (one_pow 2) g

/-- The height cutoff of a smooth invariant function is a Poincaré series of a smooth compact seed. -/
lemma exists_seed_cutoff {Y : ℝ} (hY : 3 ≤ Y) (F : ℍ → ℂ)
    (hsm : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (hauto : ∀ γ : effectiveGamma0 N, ∀ z, F (γ • z) = F z) :
    ∃ φ : SmoothSeed, wseries (character (1 : DirichletCharacter ℂ N)) φ.val =
      fun z => ModularHeightCutoff.cutoff Y z * F z := by
  have hC : ContDiffOn ℝ ∞ (coord (fun z => ModularHeightCutoff.cutoff Y z * F z))
      CompactPoincareSeries.upper :=
    (ModularHeightCutoff.smooth (by linarith : 0 < Y)).mul hsm
  have hA : ∀ g : effectiveGamma0 N, ∀ z, ModularHeightCutoff.cutoff Y (g • z) * F (g • z) =
      ModularHeightCutoff.cutoff Y z * F z := by
    intro g z
    rw [hauto]
    exact congrArg (fun w : ℂ => w * F z) (ModularHeightCutoffCore.invariant_effective Y g.val z)
  have hcov : ∀ z, ModularHeightCutoff.cutoff Y z * F z ≠ 0 →
      ∃ g : effectiveGamma0 N, g • z ∈ ModularHeightCutoffCore.core (effectiveGamma0 N) Y := by
    intro z hz
    apply ModularHeightCutoffCore.support_orbit_core (effectiveGamma0 N) hY z
    intro he
    exact hz (by rw [he, zero_mul])
  obtain ⟨φ, hφs, hφ, he⟩ := SubgroupCompactPoincare.exists_seed (effectiveGamma0 N)
    (fun z => ModularHeightCutoff.cutoff Y z * F z) hC hA _
    (ModularHeightCutoffCore.compact_core (effectiveGamma0 N) Y) hcov
  refine ⟨⟨φ, hφs, hφ⟩, ?_⟩
  funext z
  have := congrFun he z
  simp only [WeightedCompactPoincare.wseries, WeightedCompactPoincare.wterm, character_one_apply,
    inv_one, one_mul]
  exact this


lemma norm_cutoff_le_one {Y : ℝ} (hY : 3 ≤ Y) (z : ℍ) : ‖ModularHeightCutoff.cutoff Y z‖ ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := ModularHeightCutoff.cutoff_range hY z
  have : ModularHeightCutoff.cutoff Y z = (((ModularHeightCutoff.cutoff Y z).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [h2])
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

lemma continuous_cutoff {Y : ℝ} (hY : 0 < Y) : Continuous (ModularHeightCutoff.cutoff Y) :=
  continuous_of_coord (ModularHeightCutoff.smooth hY).continuousOn

lemma continuous_hypGradNorm {F : ℍ → ℂ} (hsm : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) :
    Continuous (hypGradNorm F) := by
  have h1 : ContinuousOn (fderiv ℝ (coord F)) CompactPoincareSeries.upper :=
    hsm.continuousOn_fderiv_of_isOpen CompactEuclideanGreen.upper_open (by simp)
  have h2 : Continuous (fun z : ℍ => fderiv ℝ (coord F) (z : ℂ)) :=
    h1.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  unfold hypGradNorm
  fun_prop

end Helpers

section Main
variable {N : ℕ} [NeZero N]

/-- **Smooth automorphic functions with rapidly decaying jets lie in `dom Δ`.**  If the `L²` class `g` is a.e.
equal to a smooth `Γ₀(N)`-invariant `F` such that `F`, `Delta F` and `hypGradNorm F` decay exponentially at every
cusp, then `g ∈ dom Δ` and `Δ g` is represented a.e. by `Delta F`.

Closed-graph argument: the modular-height cutoffs `c_Y F` are Poincaré series of smooth compact seeds, so
(`AutomorphicLaplacianTests.test_domain`) lie in `dom Δ` with `Δ (c_Y F) = Delta (c_Y F)`; the error
`Delta (c_Y F) - c_Y Delta F` is bounded by `C (|F| + hypGradNorm F)` (`CutoffJet.cutoff_error_bound`) and vanishes
pointwise for large `Y`; dominated convergence gives `c_Y F → F`, `Δ (c_Y F) → Delta F` in `L²`, and `Δ` is closed. -/
theorem mem_domain_of_smooth_decay (g : DomainL2 N) (F : ℍ → ℂ)
    (hrep : g =ᵐ[volume.restrict (gamma0Domain N)] F)
    (hsm : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (hauto : ∀ (γ : effectiveGamma0 N) (z : ℍ), F (γ • z) = F z)
    (hF : TernaryThetaDomainPairing.AllCuspDecay F)
    (hgrad : TernaryThetaDomainPairing.AllCuspDecay (hypGradNorm F))
    (hΔ : TernaryThetaDomainPairing.AllCuspDecay (Delta F)) :
    ∃ hd : g ∈ Domain (character (1 : DirichletCharacter ℂ N)) (norm_character (1 : DirichletCharacter ℂ N)),
      (laplacian (character (1 : DirichletCharacter ℂ N)) (norm_character (1 : DirichletCharacter ℂ N))
        ⟨g, hd⟩ : DomainL2 N) =ᵐ[volume.restrict (gamma0Domain N)] Delta F := by
  set μ := volume.restrict (gamma0Domain N) with hμ
  set ρ := character (1 : DirichletCharacter ℂ N) with hρdef
  have hρ := norm_character (1 : DirichletCharacter ℂ N)
  have hFc : Continuous F := continuous_of_coord hsm.continuousOn
  have hsm2 : ContDiffOn ℝ 2 (coord F) CompactPoincareSeries.upper := hsm.of_le (by simp)
  have hΔc : Continuous (Delta F) := continuous_Delta hsm2
  have hgc := continuous_hypGradNorm hsm
  obtain ⟨B1, hB1, hb1⟩ := bound_on_subgroupDomain (effectiveGamma0 N) F hFc hF
  obtain ⟨B2, hB2, hb2⟩ := bound_on_subgroupDomain (effectiveGamma0 N) _ hgc hgrad
  obtain ⟨B3, hB3, hb3⟩ := bound_on_subgroupDomain (effectiveGamma0 N) _ hΔc hΔ
  obtain ⟨C, hC, hCb⟩ := CutoffJet.cutoff_error_bound
  have hFmem : MemLp F 2 μ := memLp_of_bound hFc.aestronglyMeasurable hb1
  have hΔmem : MemLp (Delta F) 2 μ := memLp_of_bound hΔc.aestronglyMeasurable hb3
  let Y : ℕ → ℝ := fun n => (n : ℝ) + 3
  have hY3 : ∀ n, 3 ≤ Y n := fun n => by simp only [Y]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  let T : ℕ → ℍ → ℂ := fun n z => ModularHeightCutoff.cutoff (Y n) z * F z
  let D : ℕ → ℍ → ℂ := fun n => Delta (T n)
  have hTc : ∀ n, Continuous (T n) := fun n =>
    (continuous_cutoff (by linarith [hY3 n])).mul hFc
  have hTb : ∀ n z, ‖T n z‖ ≤ ‖F z‖ := fun n z => by
    simp only [T, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le_one (hY3 n) z)
  have hTmem : ∀ n, MemLp (T n) 2 μ := fun n =>
    memLp_of_bound (hTc n).aestronglyMeasurable (fun z hz => (hTb n z).trans (hb1 z hz))
  have hT2 : ∀ n, ContDiffOn ℝ 2 (coord (T n)) CompactPoincareSeries.upper := fun n =>
    (((ModularHeightCutoff.smooth (by linarith [hY3 n])).mul hsm).of_le (by simp))
  have hDc : ∀ n, Continuous (D n) := fun n => continuous_Delta (hT2 n)
  have hDb : ∀ n, ∀ z ∈ gamma0Domain N, ‖D n z‖ ≤ B3 + C * (B1 + B2) := by
    intro n z hz
    have h1 := hCb (Y n) (hY3 n) F hsm z
    have h2 : D n z = ModularHeightCutoff.cutoff (Y n) z * Delta F z +
        (Delta (fun w => ModularHeightCutoff.cutoff (Y n) w * F w) z -
          ModularHeightCutoff.cutoff (Y n) z * Delta F z) := by simp only [D, T]; ring
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le_one (hY3 n) z)).trans (hb3 z hz)
    · refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add (hb1 z hz) (hb2 z hz)) hC)
  have hDmem : ∀ n, MemLp (D n) 2 μ := fun n => memLp_of_bound (hDc n).aestronglyMeasurable (hDb n)
  have hev : ∀ z : ℍ, ∀ᶠ n in Filter.atTop, ModularHeightCutoff.cutoff (Y n) z = 1 ∧
      D n z = Delta F z := by
    intro z
    obtain ⟨Y0, -, h⟩ := CutoffJet.cutoff_error_eventually_zero (F := F) z
    filter_upwards [Filter.eventually_ge_atTop ⌈Y0⌉₊] with n hn
    exact h (Y n) (by
      have := Nat.le_ceil Y0
      have h' : ((⌈Y0⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      simp only [Y]; linarith)
  -- seeds
  choose φ hφ using fun n => exists_seed_cutoff (N := N) (hY3 n) F hsm hauto
  let u : ℕ → Domain ρ hρ := fun n => AutomorphicLaplacianTests.testVector ρ hρ (φ n)
  have hval : ∀ n, ((u n : Domain ρ hρ) : DomainL2 N) = (hTmem n).toLp (T n) := by
    intro n
    refine Lp.ext ?_
    have h1 := (wseries_memLp ρ hρ (φ n).property.1 (φ n).property.2.continuous).coeFn_toLp
    have h2 := (hTmem n).coeFn_toLp
    have h3 : wseries ρ (φ n).val = T n := hφ n
    refine (h1.trans (Filter.Eventually.of_forall fun z => congrFun h3 z)).trans h2.symm
  have hlap : ∀ n, laplacian ρ hρ (u n) = (hDmem n).toLp (D n) := by
    intro n
    refine Lp.ext ?_
    have h1 := AutomorphicLaplacianTests.test_apply_ae ρ hρ (φ n)
    have h2 := (hDmem n).coeFn_toLp
    have h3 : ClosedFormTestGreen.differential ρ (φ n) = D n := by
      simp only [ClosedFormTestGreen.differential, D]
      rw [hφ n]
    refine (h1.trans (Filter.Eventually.of_forall fun z => congrFun h3 z)).trans h2.symm
  have hg_eq : g = hFmem.toLp F := Lp.ext (hrep.trans hFmem.coeFn_toLp.symm)
  have t1 := tendsto_toLp_of_bdd T F hTmem hFmem B1
    (fun n => (ae_restrict_iff' (measurableSet_gamma0Domain N)).mpr
      (Filter.Eventually.of_forall fun z hz => (hTb n z).trans (hb1 z hz)))
    (Filter.Eventually.of_forall fun z => tendsto_const_nhds.congr' ((hev z).mono fun n hn => by
      simp only [T, hn.1, one_mul]))
  have t2 := tendsto_toLp_of_bdd D (Delta F) hDmem hΔmem (B3 + C * (B1 + B2))
    (fun n => (ae_restrict_iff' (measurableSet_gamma0Domain N)).mpr
      (Filter.Eventually.of_forall fun z hz => hDb n z hz))
    (Filter.Eventually.of_forall fun z => tendsto_const_nhds.congr' ((hev z).mono fun n hn => hn.2.symm))
  obtain ⟨hd, hLg⟩ := mem_domain_of_approx ρ hρ g (hΔmem.toLp (Delta F)) u
    (by simp only [hval, hg_eq]; exact t1) (by simp only [hlap]; exact t2)
  refine ⟨hd, ?_⟩
  rw [hLg]
  exact hΔmem.coeFn_toLp

end Main

/-- **Smooth decaying eigenfunctions lie in `dom Δ`.** -/
theorem mem_domain_of_smooth_eigen {N : ℕ} [NeZero N] (g : DomainL2 N) (F : ℍ → ℂ) (lam : ℝ)
    (hrep : CuspidalZeroMode.representative (1 : DirichletCharacter ℂ N) g =ᵐ[volume] F)
    (hsm : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (hauto : ∀ (γ : effectiveGamma0 N) (z : ℍ), F (γ • z) = F z)
    (heig : ∀ z, Delta F z = (lam : ℂ) * F z)
    (hF : TernaryThetaDomainPairing.AllCuspDecay F)
    (hgrad : TernaryThetaDomainPairing.AllCuspDecay (hypGradNorm F)) :
    ∃ hd : g ∈ Domain (character (1 : DirichletCharacter ℂ N)) (norm_character (1 : DirichletCharacter ℂ N)),
      (laplacian (character (1 : DirichletCharacter ℂ N)) (norm_character (1 : DirichletCharacter ℂ N))
        ⟨g, hd⟩ : DomainL2 N) = (lam : ℂ) • g := by
  have hΔ : TernaryThetaDomainPairing.AllCuspDecay (Delta F) := by
    intro σ
    obtain ⟨A, hA, b, hb, Y, h⟩ := hF σ
    refine ⟨|lam| * A, by positivity, b, hb, Y, fun z hz => ?_⟩
    rw [heig, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z hz) (abs_nonneg _)
  have hgF : g =ᵐ[volume.restrict (gamma0Domain N)] F :=
    (CuspidalZeroMode.representative_ae_domain (1 : DirichletCharacter ℂ N) g).symm.trans
      (ae_restrict_of_ae hrep)
  obtain ⟨hd, h⟩ := mem_domain_of_smooth_decay g F hgF hsm hauto hF hgrad hΔ
  refine ⟨hd, Lp.ext ?_⟩
  filter_upwards [h, Lp.coeFn_smul (lam : ℂ) g, hgF] with z h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, heig, smul_eq_mul]

end DirichletWeylBound.POS
