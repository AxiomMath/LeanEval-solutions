module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortAFEFrequencySum
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortDyadicCoarseBounds
open DyadicPoisson DyadicRescale NormalizedMinusEstimate ShortFrequencyDecay ShortAFEFrequencyDecay
open ShortUniformRescale

lemma radius_le (n : DyadicSeries.Scale) {c : ℝ} (hc : 1≤c) :
    radius (argumentScale n c)≤c*Real.sqrt (volumeScale n) := by
  have hH := sqrt_volume_one n
  have hH0 : 0≤Real.sqrt (volumeScale n) := Real.sqrt_nonneg _
  have hc0 : 0≤c := zero_le_one.trans hc
  unfold radius argumentScale
  rw [inv_div]
  apply max_le
  · nlinarith
  apply max_le
  · exact (div_le_self hH0 hc).trans (by nlinarith)
  · exact (div_le_self hc0 hH).trans (by nlinarith)

lemma product_le (n : DyadicSeries.Scale) {c : ℝ} (hc : 1≤c) :
    (∏i,(1+c/scales n i))≤8*c^3 := by
  calc
    _ ≤ ∏_i : Fin 3,2*c := by
      apply Finset.prod_le_prod₀
      · intro i _;have hN:=scales_pos n i;have hc0:=zero_le_one.trans hc;positivity
      · intro i _;have h := div_le_self (zero_le_one.trans hc) (scales_one n i);linarith
    _ = _ := by simp;ring

lemma saving_le (b : Bool) (X : ℝ) : saving b X≤1 := by
  cases b <;> exact min_le_left _ _

lemma coarse_scalar {Q Δ T c H R S P : ℝ} (_hQ : 1≤Q) (_hD : 0≤Δ) (hDT : Δ≤T)
    (hT : 1≤T) (hTQ : T≤Q) (hc : 1≤c) (hH : 1≤H) (hR : 1≤R) (hRc : R≤c*H)
    (hS : 0≤S) (hS1 : S≤1) (hP : 0≤P) (hPbound : P≤8*c^3) :
    H*Δ*T^(19/4:ℝ)*R^(27/4:ℝ)*S^(1/4:ℝ)*P≤8*Q^6*c^10*(H^2)^4 := by
  have hTp : T^(19/4:ℝ)≤T^5 := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hRp : R^(27/4:ℝ)≤(c*H)^7 := by
    calc
      _ ≤ R^7 := by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
      _ ≤ _ := by gcongr
  have hSp : S^(1/4:ℝ)≤1 := Real.rpow_le_one hS hS1 (by norm_num)
  calc
    _ ≤ H*T*T^5*(c*H)^7*1*(8*c^3) := by gcongr
    _ = 8*T^6*c^10*(H^2)^4 := by ring
    _ ≤ _ := by gcongr

/-- Coarse polynomial cost used only for proving arbitrarily small dyadic tails. -/
theorem exists_fourier_bound (B : ℝ) (hB : 0<B) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → 1≤c → 2≤(q:ℝ)*T → ∀b : Bool,
      (∑'m,‖FourierTransform.fourier (ShortDyadicWeight.weight χ T Δ d c n b)
        (MultidimensionalPoisson.latticePoint 3 c⁻¹ m)‖)≤
        C*((q:ℝ)*T)^6*c^10*(volumeScale n)^4*
          DyadicTailDecay.decay B ((q:ℝ)*T) d (scales n 0) (scales n 1) (scales n 2) := by
  obtain ⟨C,hC,hb⟩ := ShortAFEFrequencySum.exists_fourier_sum_bound (4*B/3) (by positivity) 4 (by norm_num)
  refine ⟨8*C,by positivity,?_⟩
  intro q _ χ T Δ d c n hΔ hDT hd hc hQ b
  have hT : 1≤T := by nlinarith
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hTQ : T≤(q:ℝ)*T := by nlinarith
  have hc0 : 0<c := zero_lt_one.trans_le hc
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc0
  have he : (afeDecay (4*B/3) q T d n)^(3/4:ℝ)=
      DyadicTailDecay.decay B ((q:ℝ)*T) d (scales n 0) (scales n 1) (scales n 2) := by
    rw [afeDecay_eq]
    change (DyadicTailDecay.decay (4*B/3) ((q:ℝ)*T) d (scales n 0) (scales n 1) (scales n 2))^(3/4:ℝ)=_
    rw [DyadicTailDecay.decay_power _ _ (by linarith) hd (scales_pos n 0) (scales_pos n 1) (scales_pos n 2)]
    congr 1
    ring
  have hh := (hb q χ T Δ d c n hΔ hDT hd hc0 b).2
  norm_num only [Nat.cast_ofNat] at hh
  rw [he] at hh
  apply hh.trans
  have hP : 0≤∏i,(1+c/scales n i) := Finset.prod_nonneg (fun i _ => by have hN:=scales_pos n i;positivity)
  have hs := coarse_scalar (show 1≤(q:ℝ)*T by linarith) (show 0≤Δ by linarith) (show Δ≤T by nlinarith)
    hT hTQ hc (sqrt_volume_one n) (radius_bounds hX).1 (radius_le n hc)
    (saving_nonneg b hX.le) (saving_le b _) hP (product_le n hc)
  have hE := (DyadicTailDecay.decay_pos B (show 0<(q:ℝ)*T by linarith) hd (scales_pos n 0) (scales_pos n 1) (scales_pos n 2)).le
  have h := mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le hE)
  rw [Real.sq_sqrt (volumeScale_pos n).le] at h
  convert h using 1 <;> ring

end DirichletWeylBound.ShortDyadicCoarseBounds
