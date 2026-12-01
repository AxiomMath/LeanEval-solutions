module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Api
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.LaplacianCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.GreenFdo

set_option maxSynthPendingDepth 3

/-!
# POS-U: `Δ` commutes with `MvecU` (U4)

Generic form of `Delta_Mvec` (`POS/Equiv/LaplacianCore.lean`) for an arbitrary vector `G : VecIndex q → ℍ → ℂ`
of continuous rapidly decaying components replacing `θ*F`: differentiation under the integral, the
intertwining of the kernel, and Green on `fdo` (taken as a hypothesis `hGreen`, supplied for
`G = projectU ∘ θ*F` by `green_fdo_eqU`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Unit
open UpperHalfPlane Complex MeasureTheory Set Filter CongruenceSubgroup
open TernaryThetaPrincipalDomain EffectiveNebentypus AutomorphicLaplacian CompactQuotientL2 HyperbolicQuotient
open DirichletWeylBound.POS

variable {q : ℕ} [NeZero q]

/-- Coefficient data for the `τ`-integral against the projected kernel (copy of `wB_coeff_data` for a general
component `V`). -/
theorem wB_coeff_data_gen (b : Bool) {V : ℍ → ℂ} (hc : Continuous V) (hr : HalfPlaneRapidDecay.Rapid V) :
    Continuous (fun τ : ℍ => (wB b τ : ℂ) * star (V τ)) ∧
    ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im →
      τ.im ^ m * ‖(wB b τ : ℂ) * star (V τ)‖ ≤ C := by
  have hw : ∀ τ : ℍ, 1/2 ≤ τ.im → 0 ≤ wB b τ ∧ wB b τ ≤ 2 + τ.im := by
    intro τ hτ
    have hs := Real.sqrt_pos.mpr τ.im_pos
    have hsq := Real.sq_sqrt τ.im_pos.le
    have h2 : (1/2:ℝ) ≤ Real.sqrt τ.im := by nlinarith
    cases b
    · simp only [wB, AffineCompactAdjoint.evenWeight, Bool.false_eq_true, if_false]
      exact ⟨hs.le, by nlinarith⟩
    · simp only [wB, AffineCompactAdjoint.oddWeight, if_true]
      refine ⟨(inv_pos.2 hs).le, ?_⟩
      have : (Real.sqrt τ.im)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hs (by norm_num)]; linarith
      linarith [τ.im_pos]
  refine ⟨?_, fun m => ?_⟩
  · have hw : Continuous (fun τ : ℍ => (wB b τ : ℂ)) := by
      refine Complex.continuous_ofReal.comp ?_
      cases b
      · exact AffineCompactAdjoint.continuous_evenWeight
      · exact AffineCompactAdjoint.continuous_oddWeight
    exact hw.mul hc.star
  · obtain ⟨C1, hC1, h1⟩ := hr m
    obtain ⟨C2, hC2, h2⟩ := hr (m+1)
    refine ⟨2 * C1 + C2, fun τ hτ => ?_⟩
    obtain ⟨hw0, hw1⟩ := hw τ hτ
    have e : ‖(wB b τ : ℂ) * star (V τ)‖ = wB b τ * ‖V τ‖ := by
      simp [norm_mul, Complex.norm_real, abs_of_nonneg hw0]
    rw [e]
    have a1 := h1 τ hτ
    have a2 := h2 τ hτ
    have hy := τ.im_pos
    calc τ.im ^ m * (wB b τ * ‖V τ‖)
        ≤ τ.im ^ m * ((2 + τ.im) * ‖V τ‖) := by gcongr
      _ = 2 * (τ.im ^ m * ‖V τ‖) + τ.im ^ (m+1) * ‖V τ‖ := by ring
      _ ≤ 2 * C1 + C2 := by linarith

/-- The `fdo`-integral operator against the projected kernel for an arbitrary vector `G` (`MvecU` for
`G = projectU ∘ θ*F`). -/
def Mgen (b : Bool) (G : VecIndex q → ℍ → ℂ) (z : ℍ) : ℂ :=
  ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, star (G r τ) *
    TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ

theorem MvecU_eq_Mgen (b : Bool) (F : ℍ → ℂ) :
    MvecU (q := q) b F = Mgen b (shintaniVecU (q := q) b F) := by
  funext z; cases b <;> rfl

/-- Differentiation under the integral for `Mgen` (copy of `Delta_Mvec_integral`). -/
theorem Delta_Mgen_integral (b : Bool) {G : VecIndex q → ℍ → ℂ} (hGc : ∀ r, Continuous (G r))
    (hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r)) (z : ℍ) :
    CompactQuotientGreen.Delta (Mgen b G) z = ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) *
      ∑ r, star (G r τ) *
        CompactQuotientGreen.Delta
          (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) z := by
  have hup : IsOpen CompactPoincareSeries.upper := isOpen_lt continuous_const Complex.continuous_im
  have hz : (z : ℂ) ∈ CompactPoincareSeries.upper := z.im_pos
  set c : VecIndex q → ℍ → ℂ := fun r τ => (wB b τ : ℂ) * star (G r τ) with hc
  have hint : ∀ z' : ℍ, ∀ r, MeasureTheory.IntegrableOn (fun τ => c r τ *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z' τ) ModularGroup.fdo := by
    intro z' r
    exact TernaryThetaAffineProjectedInverseConvergence.component_integrable b (q*q) r _
      (hGc r) (hGr r) z'
  have heq : CompactQuotientGreen.coord (Mgen b G) = fun x : ℂ => ∑ r : VecIndex q,
      ∫ τ in ModularGroup.fdo, c r τ * CompactQuotientGreen.coord
        (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r p τ) x := by
    funext x
    unfold CompactQuotientGreen.coord
    rw [Mgen, ← MeasureTheory.integral_finset_sum _ (fun r _ => hint _ r)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [hc, Finset.mul_sum, mul_assoc]
  have hcont : ∀ r, Continuous (c r) := fun r => (wB_coeff_data_gen b (hGc r) (hGr r)).1
  have hrap : ∀ r, ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ^ m * ‖c r τ‖ ≤ C :=
    fun r => (wB_coeff_data_gen b (hGc r) (hGr r)).2
  have hK := fun r => hypLap_kernel_integral b r (c r) (hcont r) (hrap r) hz
  unfold CompactQuotientGreen.Delta
  rw [heq, CompactPoincareLaplacian.hypLap_sum]
  · simp_rw [fun r => (hK r).1]
    rw [← MeasureTheory.integral_finset_sum _ (fun r _ => (hK r).2)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only [hc, Finset.mul_sum, mul_assoc, CompactQuotientGreen.Delta]
  · intro r _
    exact ((contDiffOn_kernel_integral b r (c r) (hcont r) (hrap r)).contDiffAt (hup.mem_nhds hz)).of_le
      (by simp)
/-- Integrability of `wB · conj V · Θ_r(z, ·)` on `fdo` for a continuous rapidly decaying `V`. -/
theorem integrableOn_wB_kernel_gen (b : Bool) {V : ℍ → ℂ} (hc : Continuous V)
    (hr : HalfPlaneRapidDecay.Rapid V) (r : VecIndex q) (z : ℍ) :
    IntegrableOn (fun τ => (wB b τ : ℂ) * star (V τ) *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) ModularGroup.fdo := by
  have hw : ∀ τ, wB b τ = RapidPeterssonPairing.weight b τ := by intro τ; cases b <;> rfl
  simp only [hw]
  exact TernaryThetaAffineProjectedInverseConvergence.component_integrable b (q*q) r _ hc hr z

/-- Integrability part of Green on `fdo` (copy of `green_fdo_integrable`), for vectors `G`, `H` with
`4 Δ_k G = H + shift G`. -/
theorem green_fdo_integrable_gen (b : Bool) {G H : VecIndex q → ℍ → ℂ} (hGc : ∀ r, Continuous (G r))
    (hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r)) (hHc : ∀ r, Continuous (H r))
    (hHr : ∀ r, HalfPlaneRapidDecay.Rapid (H r))
    (hHdef : ∀ r τ, H r τ = 4 * TernaryThetaKernelDifferential.weightedDelta
          (TernaryThetaHalfSummandDifferential.weight b) (G r) τ -
        TernaryThetaHalfSummandDifferential.shift b * G r τ) (z : ℍ) :
    IntegrableOn (fun τ => (wB b τ : ℂ) * ∑ r, star (G r τ) *
      TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ) ModularGroup.fdo ∧
    IntegrableOn (fun τ => (wB b τ : ℂ) * ∑ r, TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (G r) τ)) ModularGroup.fdo ∧
    IntegrableOn (fun τ => (wB b τ : ℂ) * ∑ r, star (G r τ) *
      TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) ModularGroup.fdo := by
  have hmeas : MeasurableSet ModularGroup.fdo := ModularGroup.isOpen_fdo.measurableSet
  refine ⟨?_, ?_, ?_⟩
  · -- integrand 1
    have hcoef := fun r => wB_coeff_data_gen b (hGc r) (hGr r)
    have hD := fun r : VecIndex q => weightedDelta_kernel_bound (q := q) b r z
    choose D hD0 hDb using hD
    choose Cc hCc using fun r => (hcoef r).2 4
    have hwc : Continuous (fun τ : ℍ => (wB b τ : ℂ)) := by
      have hw : ∀ τ, wB b τ = RapidPeterssonPairing.weight b τ := by intro τ; cases b <;> rfl
      simp only [hw]
      exact Complex.continuous_ofReal.comp (RapidPeterssonPairing.continuous_weight b)
    have hcont : Continuous (fun τ => (wB b τ : ℂ) * ∑ r, star (G r τ) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ) :=
      hwc.mul (continuous_finset_sum _ fun r _ =>
        (hGc r).star.mul (continuous_weightedDelta_kernel b r z))
    refine (integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne (C := ∑ r, D r * Cc r)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hmeas] with τ hτ
    have hy := RapidPeterssonPairing.fdo_height hτ
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    have e : (wB b τ : ℂ) * (star (G r τ) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ) =
        ((wB b τ : ℂ) * star (G r τ)) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ := by ring
    rw [e, norm_mul]
    have h1 := hCc r τ hy
    have h2 := hDb r τ hy
    have hn := norm_nonneg ((wB b τ : ℂ) * star (G r τ))
    calc _ ≤ ‖(wB b τ : ℂ) * star (G r τ)‖ * (D r * τ.im ^ 4) :=
          mul_le_mul_of_nonneg_left h2 hn
      _ = D r * (τ.im ^ 4 * ‖(wB b τ : ℂ) * star (G r τ)‖) := by ring
      _ ≤ D r * Cc r := mul_le_mul_of_nonneg_left h1 (hD0 r)
  · -- integrand 2
    have hDeq : ∀ r τ, TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (G r) τ =
        (H r τ +
          TernaryThetaHalfSummandDifferential.shift b * G r τ) / 4 := by
      intro r τ
      rw [hHdef r τ]
      ring
    have h2 : IntegrableOn (fun τ => ∑ r, ((1/4 : ℂ) * ((wB b τ : ℂ) *
          star (H r τ) *
            TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) +
        (1/4 * star (TernaryThetaHalfSummandDifferential.shift b)) * ((wB b τ : ℂ) *
          star (G r τ) *
            TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ))) ModularGroup.fdo :=
      integrable_finset_sum _ fun r _ =>
        ((integrableOn_wB_kernel_gen b (hHc r) (hHr r) r z).const_mul _).add
          ((integrableOn_wB_kernel_gen b (hGc r) (hGr r) r z).const_mul _)
    refine h2.congr_fun (fun τ _ => ?_) hmeas
    simp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hDeq r τ]
    simp only [Complex.star_def, map_mul, map_add, map_div₀, map_one, map_ofNat]
    ring
  · -- integrand 3
    have h2 : IntegrableOn (fun τ => ∑ r, (wB b τ : ℂ) * star (G r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) ModularGroup.fdo :=
      integrable_finset_sum _ fun r _ => integrableOn_wB_kernel_gen b (hGc r) (hGr r) r z
    refine h2.congr_fun (fun τ _ => ?_) hmeas
    simp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

/-- **`Δ` commutes with `Mgen`** (copy of `Delta_Mvec`), given the Green identity on `fdo` for the pair
`(Θ(z, ·), G)`. -/
theorem Delta_Mgen (b : Bool) {G H : VecIndex q → ℍ → ℂ} (hGc : ∀ r, Continuous (G r))
    (hGr : ∀ r, HalfPlaneRapidDecay.Rapid (G r)) (hHc : ∀ r, Continuous (H r))
    (hHr : ∀ r, HalfPlaneRapidDecay.Rapid (H r))
    (hHdef : ∀ r τ, H r τ = 4 * TernaryThetaKernelDifferential.weightedDelta
          (TernaryThetaHalfSummandDifferential.weight b) (G r) τ -
        TernaryThetaHalfSummandDifferential.shift b * G r τ)
    (hGreen : ∀ z : ℍ, ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, star (G r τ) *
      TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ =
    ∫ τ in ModularGroup.fdo, (wB b τ : ℂ) * ∑ r, TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (G r) τ)) :
    CompactQuotientGreen.Delta (Mgen b G) = Mgen b H := by
  funext z
  obtain ⟨i1, i2, i3⟩ := green_fdo_integrable_gen b hGc hGr hHc hHr hHdef z
  have hG := hGreen z
  rw [Delta_Mgen_integral b hGc hGr z]
  unfold Mgen
  simp_rw [TernaryThetaAffineProjectedKernelDifferential.intertwining, hHdef]
  set S : ℂ := TernaryThetaHalfSummandDifferential.shift b with hS
  have hSs : star S = S := by
    rw [hS]; unfold TernaryThetaHalfSummandDifferential.shift; split_ifs <;> simp
  have e1 : ∀ τ : ℍ, (wB b τ : ℂ) * ∑ r, star (G r τ) *
      (4 * TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ -
        S * TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) =
      4 * ((wB b τ : ℂ) * ∑ r, star (G r τ) *
        TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (fun t => TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z t) τ) -
      S * ((wB b τ : ℂ) * ∑ r, star (G r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) := by
    intro τ
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, mul_left_comm _ S, mul_left_comm _ (4:ℂ)]
  have e2 : ∀ τ : ℍ, (wB b τ : ℂ) * ∑ r, star (4 * TernaryThetaKernelDifferential.weightedDelta
        (TernaryThetaHalfSummandDifferential.weight b) (G r) τ -
        S * G r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ =
      4 * ((wB b τ : ℂ) * ∑ r, TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ *
      star (TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
        (G r) τ)) -
      S * ((wB b τ : ℂ) * ∑ r, star (G r τ) *
        TernaryThetaAffineProjectedKernelDifferential.kernel b (q*q) r z τ) := by
    intro τ
    simp only [star_sub, star_mul', hSs, map_ofNat, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have h4 : star (4 : ℂ) = 4 := by simp
    rw [h4]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e1, e2]
  rw [integral_sub (i1.const_mul 4) (i3.const_mul S), integral_sub (i2.const_mul 4) (i3.const_mul S),
    integral_const_mul, integral_const_mul, integral_const_mul, hG]

/-! ### Linearity of the weight-`k` Laplacian over finite sums -/

section Linear
open GreenFlux

lemma D1_sum_of_diff {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Fi : ι → ℂ → ℂ) (e : ℂ) {y : ℂ}
    (hd : ∀ i, DifferentiableAt ℝ (Fi i) y) :
    D1 (fun y => ∑ i ∈ s, c i * Fi i y) e y = ∑ i ∈ s, c i * D1 (Fi i) e y := by
  have h := HasFDerivAt.fun_sum (u := s) (A := fun i => fun y => c i * Fi i y)
    (A' := fun i => c i • fderiv ℝ (Fi i) y) (x := y)
    (fun i _ => ((hd i).hasFDerivAt).const_mul (c i))
  simp only [D1]
  rw [h.fderiv]
  simp [ContinuousLinearMap.sum_apply]

lemma D1_D1_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (Fi : ι → ℂ → ℂ)
    (hFi : ∀ i, ContDiffOn ℝ 2 (Fi i) upper) (e e' : ℂ) {y : ℂ} (hy : y ∈ upper) :
    D1 (D1 (fun y => ∑ i ∈ s, c i * Fi i y) e) e' y = ∑ i ∈ s, c i * D1 (D1 (Fi i) e) e' y := by
  have h1 : D1 (fun y => ∑ i ∈ s, c i * Fi i y) e =ᶠ[nhds y] fun y => ∑ i ∈ s, c i * D1 (Fi i) e y := by
    filter_upwards [isOpen_upper.mem_nhds hy] with y' hy'
    exact D1_sum_of_diff s c Fi e (fun i => differentiableAt_of_cd (hFi i) hy')
  have : D1 (D1 (fun y => ∑ i ∈ s, c i * Fi i y) e) e' y =
      D1 (fun y => ∑ i ∈ s, c i * D1 (Fi i) e y) e' y := by
    change fderiv ℝ (D1 (fun y => ∑ i ∈ s, c i * Fi i y) e) y e' = fderiv ℝ (fun y => ∑ i ∈ s, c i * D1 (Fi i) e y) y e'
    rw [h1.fderiv_eq]
  rw [this]
  exact D1_sum_of_diff s c (fun i => D1 (Fi i) e) e' (fun i => differentiableAt_D1 (hFi i) e hy)

end Linear

open GreenFlux in
/-- `weightedDelta` in terms of the planar directional derivatives. -/
lemma weightedDelta_eq_D1 (k : ℝ) {g : ℍ → ℂ} (hg : ContDiffOn ℝ 2 (GreenFdo.planar g) upper) (τ : ℍ) :
    TernaryThetaKernelDifferential.weightedDelta k g τ =
      -(τ.im : ℂ) ^ 2 * (D1 (D1 (GreenFdo.planar g) 1) 1 ⟨τ.re, τ.im⟩ +
          D1 (D1 (GreenFdo.planar g) Complex.I) Complex.I ⟨τ.re, τ.im⟩) +
        Complex.I * (k : ℂ) * (τ.im : ℂ) * D1 (GreenFdo.planar g) 1 ⟨τ.re, τ.im⟩ -
        (k : ℂ) * (τ.im : ℂ) * D1 (GreenFdo.planar g) Complex.I ⟨τ.re, τ.im⟩ := by
  unfold TernaryThetaKernelDifferential.weightedDelta TernaryThetaSummandDifferential.weightLap
  have hv := τ.im_pos
  have e1 := deriv2_line_h hg τ.re τ.im hv
  have e2 := deriv2_line_v hg τ.re τ.im hv
  have e3 := deriv_line_h hg τ.re τ.im hv
  have e4 := deriv_line_v hg τ.re τ.im hv
  change -(τ.im : ℂ) ^ 2 * (deriv (deriv fun s : ℝ => GreenFdo.planar g ⟨s, τ.im⟩) τ.re +
      deriv (deriv fun s : ℝ => GreenFdo.planar g ⟨τ.re, s⟩) τ.im) +
    Complex.I * (k : ℂ) * (τ.im : ℂ) * deriv (fun s : ℝ => GreenFdo.planar g ⟨s, τ.im⟩) τ.re -
    (k : ℂ) * (τ.im : ℂ) * deriv (fun s : ℝ => GreenFdo.planar g ⟨τ.re, s⟩) τ.im = _
  rw [e1, e2, e3, e4]

open GreenFlux in
/-- `weightedDelta` is linear over finite sums of functions with `C²` planar extensions. -/
theorem weightedDelta_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → ℍ → ℂ) (k : ℝ)
    (hf : ∀ i, ContDiffOn ℝ 2 (GreenFdo.planar (f i)) upper) (τ : ℍ) :
    TernaryThetaKernelDifferential.weightedDelta k (fun τ => ∑ i ∈ s, c i * f i τ) τ =
      ∑ i ∈ s, c i * TernaryThetaKernelDifferential.weightedDelta k (f i) τ := by
  have hP : GreenFdo.planar (fun τ => ∑ i ∈ s, c i * f i τ) =
      fun y => ∑ i ∈ s, c i * GreenFdo.planar (f i) y := by
    funext y; rfl
  have hcd : ContDiffOn ℝ 2 (GreenFdo.planar (fun τ => ∑ i ∈ s, c i * f i τ)) upper := by
    rw [hP]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.mul (hf i)
  have hy : (⟨τ.re, τ.im⟩ : ℂ) ∈ upper := τ.im_pos
  rw [weightedDelta_eq_D1 k hcd, hP]
  have hd : ∀ i, DifferentiableAt ℝ (GreenFdo.planar (f i)) (⟨τ.re, τ.im⟩ : ℂ) :=
    fun i => differentiableAt_of_cd (hf i) hy
  rw [D1_D1_sum s c _ hf 1 1 hy, D1_D1_sum s c _ hf Complex.I Complex.I hy, D1_sum_of_diff s c _ 1 hd,
    D1_sum_of_diff s c _ Complex.I hd]
  have hi : ∀ i, TernaryThetaKernelDifferential.weightedDelta k (f i) τ = _ := fun i =>
    weightedDelta_eq_D1 k (hf i) τ
  simp only [hi]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The projected lift `projectU ∘ θ*F` -/

open HalfPlaneRapidDecay in
theorem rapid_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ) (h : ∀ i ∈ s, Rapid (f i)) :
    Rapid (fun τ => ∑ i ∈ s, f i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; exact ⟨0, le_rfl, fun τ _ => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `projectU` is the average over the finite group `imageU`. -/
theorem projectU_apply_eq_sum (V : VecIndex q → ℂ) (r : VecIndex q) :
    projectU (q*q) V r = ∑ h : imageU (q*q), ((Fintype.card (imageU (q*q)) : ℂ)⁻¹) * V (h.val r) := by
  simp only [projectU, FinitePermutationProjector.linear, LinearMap.coe_mk, AddHom.coe_mk,
    FinitePermutationProjector.project, Finset.mul_sum]

open HalfPlaneRapidDecay in
/-- Continuity and rapid decay pass to the components of `projectU` of a vector family. -/
theorem projectU_components {V : VecIndex q → ℍ → ℂ} (hc : ∀ r, Continuous (V r))
    (hr : ∀ r, Rapid (V r)) (r : VecIndex q) :
    Continuous (fun τ => projectU (q*q) (fun s => V s τ) r) ∧
      Rapid (fun τ => projectU (q*q) (fun s => V s τ) r) := by
  have e : (fun τ => projectU (q*q) (fun s => V s τ) r) =
      fun τ => ∑ h : imageU (q*q),
        ((Fintype.card (imageU (q*q)) : ℂ)⁻¹) * V (h.val r) τ := by
    funext τ
    exact projectU_apply_eq_sum (fun s => V s τ) r
  rw [e]
  exact ⟨continuous_finset_sum _ fun h _ => continuous_const.mul (hc _),
    rapid_finset_sum _ _ fun h _ => (hr _).const_mul _⟩

/-- `shintaniVecU` is a constant-coefficient finite linear combination of the components of `θ*F`. -/
theorem shintaniVecU_eq_sum (b : Bool) (F : ℍ → ℂ) (r : VecIndex q) (τ : ℍ) :
    shintaniVecU (q := q) b F r τ =
      ∑ s, projectU (q*q) (Pi.single s 1) r * shintaniVec (q := q) b F s τ := by
  unfold shintaniVecU
  have h : (fun s => shintaniVec (q := q) b F s τ) =
      ∑ s, shintaniVec (q := q) b F s τ • (Pi.single s (1 : ℂ) : VecIndex q → ℂ) := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

theorem shintaniVecU_continuous (b : Bool) {G : ℍ → ℂ} (hG : RegularRep q G) (r : VecIndex q) :
    Continuous (shintaniVecU (q := q) b G r) := by
  have : shintaniVecU (q := q) b G r = fun τ =>
      ∑ s, projectU (q*q) (Pi.single s 1) r * shintaniVec (q := q) b G s τ :=
    funext (shintaniVecU_eq_sum b G r)
  rw [this]
  exact continuous_finset_sum _ fun s _ => continuous_const.mul (shintaniVec_continuous b hG s)

theorem shintaniVecU_rapid (b : Bool) {G : ℍ → ℂ} (hG : RegularRep q G) (r : VecIndex q) :
    HalfPlaneRapidDecay.Rapid (shintaniVecU (q := q) b G r) := by
  have : shintaniVecU (q := q) b G r = fun τ =>
      ∑ s, projectU (q*q) (Pi.single s 1) r * shintaniVec (q := q) b G s τ :=
    funext (shintaniVecU_eq_sum b G r)
  rw [this]
  have key : ∀ t : Finset (VecIndex q), HalfPlaneRapidDecay.Rapid (fun τ =>
      ∑ s ∈ t, projectU (q*q) (Pi.single s 1) r * shintaniVec (q := q) b G s τ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro n; exact ⟨0, le_rfl, fun τ _ => by simp⟩
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((shintaniVec_rapid b hG a).const_mul _).add ih
  exact key _

/-- `θ*(ΔF) = 4 Δ_k θ*F - shift θ*F` for the projected lift (linearity of `Δ_k` and `shintaniVec_Delta`). -/
theorem shintaniVecU_Delta (b : Bool) {F : ℍ → ℂ} (hF : IsRegTest q F) (r : VecIndex q) (τ : ℍ) :
    shintaniVecU (q := q) b (CompactQuotientGreen.Delta F) r τ =
      4 * TernaryThetaKernelDifferential.weightedDelta (TernaryThetaHalfSummandDifferential.weight b)
          (shintaniVecU (q := q) b F r) τ -
        TernaryThetaHalfSummandDifferential.shift b * shintaniVecU (q := q) b F r τ := by
  have hF' : shintaniVecU (q := q) b F r = fun τ => ∑ s, projectU (q*q) (Pi.single s 1) r *
      shintaniVec (q := q) b F s τ := funext (shintaniVecU_eq_sum b F r)
  rw [shintaniVecU_eq_sum b (CompactQuotientGreen.Delta F) r τ, hF',
    weightedDelta_finset_sum Finset.univ _ (fun s => shintaniVec (q := q) b F s) _
      (fun s => GreenFdo.liftPl_contDiffOn b hF.1 s)]
  simp_rw [shintaniVec_Delta b hF.1]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun h _ => by ring

end DirichletWeylBound.POS.Unit
