module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernelDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfZDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaZGaussian
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareSeries

set_option maxSynthPendingDepth 3

/-!
# Uniform-in-`τ` `z`-jet bounds for the half theta kernels

In the chart `p = (x, log y)` of the source variable `z`, every `z`-derivative of the Gaussian
summand `exp(2πi u Q(w) - 2π v R_z(w))` is a polynomial in `v` and `w` times the summand; the bounds
below are uniform for `v ≥ 1/2` (and for every real part `u`), with polynomial growth in `v`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KernelZJet
open UpperHalfPlane Complex Set
open TernaryThetaCoordinates TernaryThetaCoordinateJets TernaryThetaMajorant
open scoped ContDiff

/-- The `z`-chart derivatives of the Gaussian factor, uniformly for `v ≥ 1/2`, with polynomial
growth in `v`. -/
lemma gaussian_bound_poly {K : Set (ℝ×ℝ)} (hK : IsCompact K) (n : ℕ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ p ∈ K, ∀ v : ℝ, 1/2 ≤ v → ∀ w : Fin 3 → ℝ, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (fun z => TernaryThetaZGaussian.gaussian z v w) p‖ ≤
        C * (2*v)^n * ((1+‖w‖)^(2*n) * Real.exp (-a*‖w‖^2)) := by
  obtain ⟨c,hc,hcK⟩ := TernaryThetaCoercivity.compact_lower (hK.image continuous_logPoint)
  obtain ⟨B,hB,hBK⟩ := compact_jet_bound hK n
  let A := max 1 (2*Real.pi*B)
  have hA : 1 ≤ A := le_max_left _ _
  have hAp : 0 < A := lt_of_lt_of_le zero_lt_one hA
  refine ⟨Real.pi*c, (n.factorial:ℝ)*A^n, by positivity, by positivity, ?_⟩
  intro p hp v hv w j hjn
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
  let D := A*(2*v)*(1+‖w‖)^2
  have h2v : 1 ≤ 2*v := by linarith
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA h2v)
    (one_le_pow₀ (by linarith [norm_nonneg w] : 1 ≤ 1+‖w‖))
  have hjet (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ j) :
      ‖iteratedFDeriv ℝ i (fun z : ℝ×ℝ => -(2*Real.pi*v)*logMajorant z w) p‖ ≤ D^i := by
    rw [show (fun z : ℝ×ℝ => -(2*Real.pi*v)*logMajorant z w) =
      (fun z => (-(2*Real.pi*v)) • logMajorant z w) from rfl,
      iteratedFDeriv_const_smul_apply' (a := -(2*Real.pi*v))
        ((logMajorant_contDiff w).contDiffAt.of_le (by simp)), norm_smul]
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 2*Real.pi*v)]
    have h1 := mul_le_mul_of_nonneg_left (hBK p hp i (hin.trans hjn) w)
      (show 0 ≤ 2*Real.pi*v by positivity)
    have h2 : 2*Real.pi*v*B ≤ A*v := by
      have : 2*Real.pi*B ≤ A := le_max_right _ _
      nlinarith
    have h3 : 2*Real.pi*v*‖iteratedFDeriv ℝ i (fun z => logMajorant z w) p‖ ≤ D := by
      calc
        _ ≤ 2*Real.pi*v*(B*‖w‖^2) := h1
        _ = (2*Real.pi*v*B)*‖w‖^2 := by ring
        _ ≤ (A*v)*‖w‖^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ ≤ D := by
          dsimp [D]
          have : ‖w‖^2 ≤ 2*(1+‖w‖)^2 := by nlinarith [norm_nonneg w]
          nlinarith [mul_pos hAp hv0, mul_le_mul_of_nonneg_left this (mul_pos hAp hv0).le]
    exact h3.trans (le_self_pow₀ hD (by omega))
  have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp (TernaryThetaZGaussian.exponent_contDiff v w)
    (n := j) (by simpa using hjn) p (C := TernaryThetaZGaussian.gaussian p v w) (D := D)
    (fun i _ => (TernaryThetaZGaussian.norm_exp_jet i (-(2*Real.pi*v)*logMajorant p w)).le) hjet
  have he : TernaryThetaZGaussian.gaussian p v w ≤ Real.exp (-(Real.pi*c)*‖w‖^2) := by
    apply Real.exp_le_exp.mpr
    have hl := hcK (logPoint p) ⟨p,hp,rfl⟩ w
    rw [majorant_logPoint] at hl
    have hR : 0 ≤ logMajorant p w := by rw [← majorant_logPoint]; exact nonneg _ _
    have h2 := mul_le_mul_of_nonneg_right hv hR
    nlinarith [Real.pi_pos]
  calc
    _ ≤ (j.factorial:ℝ)*TernaryThetaZGaussian.gaussian p v w*D^j := hcomp
    _ ≤ (n.factorial:ℝ)*TernaryThetaZGaussian.gaussian p v w*D^n := by
      have h1 : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hjn
      have h2 : D^j ≤ D^n := pow_le_pow_right₀ hD hjn
      have hg : 0 ≤ TernaryThetaZGaussian.gaussian p v w := (Real.exp_pos _).le
      gcongr
    _ ≤ (n.factorial:ℝ)*Real.exp (-(Real.pi*c)*‖w‖^2)*D^n := by gcongr
    _ = _ := by dsimp [D]; rw [mul_pow, mul_pow, ← pow_mul]; ring

open TernaryThetaHalfZRegularity TernaryThetaPartialDerivatives TernaryThetaCosetZRegularity
  TernaryThetaNegativeJets TernaryThetaRectangularDiscriminant in
/-- Polynomial-in-`v` bound for the `n`-th chart derivative of one normalized summand. -/
lemma logTerm_bound_poly (odd : Bool) (M R : ℕ) (r : Residues M R)
    {K : Set (ℝ×ℝ)} (hK : IsCompact K) (n : ℕ) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ∀ p ∈ K, ∀ w : Fin 3 → ℤ,
      ‖iteratedFDeriv ℝ n (logTerm odd M R r τ w) p‖ ≤
        C * (2*τ.im)^(n+2) * ((1+‖physicalPoint M R r w‖)^(2*n+1) *
          Real.exp (-a*‖physicalPoint M R r w‖^2)) := by
  obtain ⟨a, C, ha, hC, hG⟩ := gaussian_bound_poly hK n
  obtain ⟨B, hB, hN⟩ := TernaryThetaNegativeJets.compact_jet_bound hK n
  have hsc (τ : ℍ) (hτ : 1/2 ≤ τ.im) (p) (hp : p ∈ K) (w : Fin 3 → ℝ) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (fun q => scalarTerm (logPoint q) τ.re τ.im w) p‖ ≤
        C * (2*τ.im)^n * ((1+‖w‖)^(2*n) * Real.exp (-a*‖w‖^2)) :=
    ((norm_iterated_scalarTerm j p τ.re τ.im w).trans (hG p hp τ.im hτ w j hj))
  have hT (τ : ℍ) (hτ : 1/2 ≤ τ.im) : 1 ≤ 2*τ.im := by linarith
  cases odd
  · refine ⟨a, C, ha, hC, fun τ hτ p hp w => ?_⟩
    set φ := physicalPoint M R r w
    have hf : logTerm false M R r τ w = fun q => (Real.sqrt τ.im : ℂ) • scalarTerm (logPoint q) τ.re τ.im φ := by
      funext q; simp [logTerm, φ]
    rw [hf, iteratedFDeriv_const_smul_apply'
      ((contDiff_scalarTerm τ.re τ.im φ).contDiffAt.of_le (by simp)), norm_smul]
    have h1 := hsc τ hτ p hp φ n le_rfl
    have hs : ‖(Real.sqrt τ.im : ℂ)‖ ≤ 2*τ.im := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sqrt_le_iff]
      have := hT τ hτ
      exact ⟨by linarith, by nlinarith [τ.im_pos]⟩
    have hT1 := hT τ hτ
    have hp1 : (1+‖φ‖)^(2*n) ≤ (1+‖φ‖)^(2*n+1) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg φ]) (by omega)
    have hp2 : (2*τ.im)^(n+1) ≤ (2*τ.im)^(n+2) := pow_le_pow_right₀ hT1 (by omega)
    calc _ ≤ (2*τ.im) * (C * (2*τ.im)^n * ((1+‖φ‖)^(2*n) * Real.exp (-a*‖φ‖^2))) :=
          mul_le_mul hs h1 (norm_nonneg _) (by positivity)
      _ = C * (2*τ.im)^(n+1) * ((1+‖φ‖)^(2*n) * Real.exp (-a*‖φ‖^2)) := by ring
      _ ≤ _ := by gcongr
  · refine ⟨a, C * B * 2^n, ha, by positivity, fun τ hτ p hp w => ?_⟩
    set φ := physicalPoint M R r w
    have hf : logTerm true M R r τ w = fun q => ((τ.im^(3/2:ℝ) : ℝ) : ℂ) •
        (logNegative q φ * scalarTerm (logPoint q) τ.re τ.im φ) := by
      funext q; simp [logTerm, φ]
    have hprod := norm_iteratedFDeriv_mul_le (logNegative_contDiff φ)
      (contDiff_scalarTerm τ.re τ.im φ) p (n := n) (by simp)
    rw [hf, iteratedFDeriv_const_smul_apply'
      (((logNegative_contDiff φ).mul (contDiff_scalarTerm τ.re τ.im φ)).contDiffAt.of_le (by simp)),
      norm_smul]
    have hT1 := hT τ hτ
    have hs : ‖((τ.im^(3/2:ℝ) : ℝ) : ℂ)‖ ≤ (2*τ.im)^2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc τ.im^(3/2:ℝ) ≤ (2*τ.im)^(3/2:ℝ) :=
            Real.rpow_le_rpow τ.im_pos.le (by linarith [τ.im_pos]) (by norm_num)
        _ ≤ (2*τ.im)^((2:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
        _ = _ := by simp
    have hsum : ‖iteratedFDeriv ℝ n (fun y => logNegative y φ * scalarTerm (logPoint y) τ.re τ.im φ) p‖ ≤
        2^n * (B * (1+‖φ‖) * (C * (2*τ.im)^n * ((1+‖φ‖)^(2*n) * Real.exp (-a*‖φ‖^2)))) := by
      refine hprod.trans ?_
      calc _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
              (B * (1+‖φ‖) * (C * (2*τ.im)^n * ((1+‖φ‖)^(2*n) * Real.exp (-a*‖φ‖^2)))) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
            have h1 := (hN p hp i hi' φ).trans
              (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg φ] : ‖φ‖ ≤ 1+‖φ‖) hB.le)
            have h2 := hsc τ hτ p hp φ (n-i) (Nat.sub_le _ _)
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
              (by positivity)
        _ = _ := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    calc _ ≤ (2*τ.im)^2 * (2^n * (B * (1+‖φ‖) * (C * (2*τ.im)^n *
            ((1+‖φ‖)^(2*n) * Real.exp (-a*‖φ‖^2))))) :=
          mul_le_mul hs hsum (norm_nonneg _) (by positivity)
      _ = _ := by ring

open TernaryThetaHalfZRegularity TernaryThetaHalfSummandDifferential
  TernaryThetaRectangularDiscriminant in
/-- Uniform-in-`τ` chart jet bound of one half kernel. -/
lemma half_chart_bound (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)
    {K : Set (ℝ×ℝ)} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ∀ p ∈ K,
      ‖iteratedFDeriv ℝ n (fun p => normalized odd M R r (logPoint p) τ) p‖ ≤ C * τ.im ^ (n+2) := by
  obtain ⟨a, C, ha, hC, hb⟩ := logTerm_bound_poly odd M R r hK n
  have hsum : Summable (fun w : Fin 3 → ℤ => (1+‖physicalPoint M R r w‖)^(2*n+1) *
      Real.exp (-a*‖physicalPoint M R r w‖^2)) :=
    TernaryThetaHalfPointBounds.summable_polynomial M R r ha (2*n+1)
  set S := ∑' w : Fin 3 → ℤ, (1+‖physicalPoint M R r w‖)^(2*n+1) *
      Real.exp (-a*‖physicalPoint M R r w‖^2)
  have hS : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  refine ⟨C * 2^(n+2) * S, by positivity, fun τ hτ p hp => ?_⟩
  have hfun : (fun p => normalized odd M R r (logPoint p) τ) =
      fun p => ∑' w, logTerm odd M R r τ w p := funext (normalized_eq_tsum odd M R r τ)
  rw [hfun, CompactSmoothSeries.iteratedFDeriv_tsum (logTerm_smooth odd M R r τ)
    (logTerm_bounds odd M R r τ) n]
  refine tsum_of_norm_bounded (a := C * (2*τ.im)^(n+2) * S)
    (hsum.hasSum.mul_left (C * (2*τ.im)^(n+2))) (fun w => ?_) |>.trans_eq ?_
  · exact hb τ hτ p hp w
  · rw [mul_pow]; ring

open TernaryThetaHalfSummandDifferential TernaryThetaAffineProjectedKernelDifferential
  TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates in
/-- Uniform-in-`τ` chart jet bound of the projected kernel. -/
lemma kernel_chart_bound (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N))
    {K : Set (ℝ×ℝ)} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ∀ p ∈ K,
      ‖iteratedFDeriv ℝ n (fun p => kernel odd N r (logPoint p) τ) p‖ ≤ C * τ.im ^ (n+2) := by
  classical
  have hs := fun s : Residues (width N) (period N) =>
    half_chart_bound odd (width N) (period N) s hK n
  choose Cs hCs hb using hs
  let H := TernaryThetaAffineSourceSpace.image N
  refine ⟨(Fintype.card H : ℝ)⁻¹ * ∑ h : H, Cs (h.val r), mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun h _ => hCs _), fun τ hτ p hp => ?_⟩
  have hfun : (fun p => kernel odd N r (logPoint p) τ) = fun p =>
      (Fintype.card H : ℂ)⁻¹ • ∑ h : H, normalized odd (width N) (period N) (h.val r) (logPoint p) τ := by
    funext p
    rw [kernel_project]
    simp [FinitePermutationProjector.project, H]
  have hcd (h : H) : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      normalized odd (width N) (period N) (h.val r) (logPoint p) τ) :=
    contDiff_normalized odd _ _ _ τ
  rw [hfun, iteratedFDeriv_const_smul_apply'
    ((ContDiff.sum (fun h _ => hcd h)).contDiffAt.of_le (by simp)), norm_smul,
    iteratedFDeriv_fun_sum_apply (fun h _ => (hcd h).contDiffAt.of_le (by simp))]
  have hcard : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  rw [norm_inv, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun h _ => hb (h.val r) τ hτ p hp).trans_eq
      (by rw [← Finset.sum_mul]))) (inv_nonneg.2 hcard.le)

open TernaryThetaHalfSummandDifferential TernaryThetaAffineProjectedKernelDifferential
  TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates in
lemma contDiff_kernel_chart (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (τ : ℍ) :
    ContDiff ℝ ∞ (fun p => kernel odd N r (logPoint p) τ) := by
  classical
  have hfun : (fun p => kernel odd N r (logPoint p) τ) = fun p =>
      (Fintype.card (TernaryThetaAffineSourceSpace.image N) : ℂ)⁻¹ •
        ∑ h : TernaryThetaAffineSourceSpace.image N,
          normalized odd (width N) (period N) (h.val r) (logPoint p) τ := by
    funext p
    rw [kernel_project]
    simp [FinitePermutationProjector.project]
  rw [hfun]
  exact (ContDiff.sum fun (h : TernaryThetaAffineSourceSpace.image N) _ =>
    contDiff_normalized odd (width N) (period N) (h.val r) τ).const_smul _

/-- The chart `z ↦ (Re z, log Im z)` from `ℂ` to the logarithmic source plane. -/
def chart (z : ℂ) : ℝ × ℝ := (z.re, Real.log z.im)

lemma contDiffOn_chart : ContDiffOn ℝ ∞ chart CompactPoincareSeries.upper :=
  Complex.reCLM.contDiff.contDiffOn.prodMk
    (Complex.imCLM.contDiff.contDiffOn.log (fun z hz => ne_of_gt hz))

lemma logPoint_chart {z : ℂ} (hz : z ∈ CompactPoincareSeries.upper) :
    logPoint (chart z) = UpperHalfPlane.ofComplex z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  apply Complex.ext
  · rfl
  · exact Real.exp_log hz

open TernaryThetaAffineProjectedKernelDifferential TernaryThetaRectangularDiscriminant
  TernaryThetaAffineCoordinates in
/-- **Uniform `z`-jet bound for the projected kernel** in `ℂ`-coordinates: on a compact `K ⊆ ℍ`, the
`k`-th real derivative in `z` is `O((Im τ)^(k+2))` uniformly for `Im τ ≥ 1/2`. -/
theorem kernel_zjet_bound_gen (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (k : ℕ) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ CompactPoincareSeries.upper) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (CompactQuotientGreen.coord
        (fun p => kernel odd N r p τ)) z‖ ≤ C * τ.im ^ (k+2) := by
  have hup : IsOpen CompactPoincareSeries.upper := isOpen_lt continuous_const Complex.continuous_im
  have hχc : ContinuousOn chart K := (contDiffOn_chart.continuousOn).mono hKs
  have hK' : IsCompact (chart '' K) := hK.image_of_continuousOn hχc
  -- bounds on the derivatives of the chart
  have hB : ∀ i : ℕ, ∃ B : ℝ, ∀ z ∈ K, ‖iteratedFDerivWithin ℝ i chart CompactPoincareSeries.upper z‖ ≤ B := by
    intro i
    have hco : ContinuousOn (fun z => iteratedFDerivWithin ℝ i chart CompactPoincareSeries.upper z) K :=
      ((contDiffOn_chart.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
        hup.uniqueDiffOn)).mono hKs
    exact hK.exists_bound_of_continuousOn hco
  choose B hB using hB
  let D : ℝ := 1 + ∑ i ∈ Finset.range (k+1), |B i|
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ i ∈ Finset.range (k+1), |B i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [D]; linarith
  have hDi (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) (z : ℂ) (hz : z ∈ K) :
      ‖iteratedFDerivWithin ℝ i chart CompactPoincareSeries.upper z‖ ≤ D^i := by
    have h1 := hB i z hz
    have h2 : |B i| ≤ ∑ j ∈ Finset.range (k+1), |B j| :=
      Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
    exact (h1.trans ((le_abs_self _).trans (h2.trans (by simp only [D]; linarith)))).trans
      (le_self_pow₀ hD1 (by omega))
  -- chart bounds on the kernel
  have hC := fun i : ℕ => kernel_chart_bound odd N r hK' i
  choose C hC0 hCb using hC
  let C0 : ℝ := ∑ i ∈ Finset.range (k+1), C i
  have hC00 : 0 ≤ C0 := Finset.sum_nonneg fun i _ => hC0 i
  refine ⟨(k.factorial : ℝ) * (C0 * 2^(k+2)) * D^k,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC00 (by positivity)))
      (pow_nonneg (by linarith) _), fun τ hτ z hz => ?_⟩
  have hzu := hKs hz
  have heq : CompactQuotientGreen.coord (fun p => kernel odd N r p τ) =ᶠ[nhds z]
      (fun p => kernel odd N r (logPoint p) τ) ∘ chart := by
    filter_upwards [hup.mem_nhds hzu] with z' hz'
    simp only [Function.comp_apply, logPoint_chart hz', CompactQuotientGreen.coord]
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ heq k).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen (s := CompactPoincareSeries.upper) k hup hzu]
  have hG := (contDiff_kernel_chart odd N r τ)
  have hmain := norm_iteratedFDerivWithin_comp_le (g := fun p => kernel odd N r (logPoint p) τ)
    (f := chart) (n := k) (s := CompactPoincareSeries.upper) (t := Set.univ) (x := z)
    (N := (k : WithTop ℕ∞)) (hG.contDiffOn.of_le (by exact_mod_cast le_top))
    (contDiffOn_chart.of_le (by exact_mod_cast le_top)) le_rfl uniqueDiffOn_univ hup.uniqueDiffOn
    (fun _ _ => Set.mem_univ _) hzu
    (C := C0 * (2*τ.im)^(k+2)) (D := D) ?_ (fun i h1 h2 => hDi i h1 h2 z hz)
  · refine hmain.trans_eq ?_
    rw [mul_pow]; ring
  · intro i hi
    rw [iteratedFDerivWithin_univ]
    have h1 := hCb i τ hτ (chart z) ⟨z, hz, rfl⟩
    have hT : 1 ≤ 2*τ.im := by linarith
    have h2 : C i * τ.im^(i+2) ≤ C0 * (2*τ.im)^(k+2) := by
      have : C i ≤ C0 := Finset.single_le_sum (f := C) (fun j _ => hC0 j)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have h3 : τ.im^(i+2) ≤ (2*τ.im)^(i+2) :=
        pow_le_pow_left₀ τ.im_pos.le (by linarith [τ.im_pos]) _
      have h4 : (2*τ.im)^(i+2) ≤ (2*τ.im)^(k+2) := pow_le_pow_right₀ hT (by omega)
      have := hC0 i
      calc _ ≤ C0 * τ.im^(i+2) := mul_le_mul_of_nonneg_right ‹C i ≤ C0› (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h4) hC00
    exact h1.trans h2

end DirichletWeylBound.KernelZJet
