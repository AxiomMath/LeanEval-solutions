module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortAFEFrequencyDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.SharpLatticeInterpolation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEInterpolationPowers

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortAFEFrequencySum
open Complex MeasureTheory Set CoupledPoissonWeight DyadicPoisson DyadicRescale NormalizedMinusEstimate
open MultidimensionalPoisson ShortFrequencyDecay ShortAFEFrequencyDecay
open scoped FourierTransform

/-- Full absolute anisotropic Fourier-lattice sum, with every parameter loss explicit. -/
theorem exists_fourier_sum_bound (L : ℝ) (hL : 0<L) (k : ℕ) (hk : 3<k) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ) (n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → 0<c → ∀b : Bool,
      Summable (fun m => ‖𝓕 (ShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖) ∧
      (∑'m,‖𝓕 (ShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖)≤
        C*Real.sqrt (volumeScale n)*Δ*T^(4+3/(k:ℝ))*
          (radius (argumentScale n c))^(6+3/(k:ℝ))*(saving b (argumentScale n c))^(1-3/(k:ℝ))*(afeDecay L q T d n)^(3/(k:ℝ))*
            ∏i,(1+c/scales n i) := by
  obtain ⟨A,hA,hAb⟩ := exists_stationary
  obtain ⟨B,hB,hBb⟩ := ShortAFEFrequencyDecay.exists_decay L hL k
  obtain ⟨W,hW,hWb⟩ := SharpLatticeInterpolation.sum_bound (k:ℝ) (by exact_mod_cast hk)
  refine ⟨(A^(1-3/(k:ℝ))*B^(3/(k:ℝ)))*W,by positivity,?_⟩
  intro q _ χ T Δ d c n hΔ hDT hd hc b
  have hD : 0<Δ := by linarith
  have hT : 0<T := by nlinarith
  have hH : 0<Real.sqrt (volumeScale n) := Real.sqrt_pos.mpr (volumeScale_pos n)
  have hX : 0<argumentScale n c := div_pos hH hc
  have hR := zero_lt_one.trans_le (radius_bounds hX).1
  have hS := saving_nonneg b hX.le
  have hE := (afeDecay_pos L (q:=q) hT hd n).le
  have hb := hWb
    (A*Δ*T*Real.sqrt (volumeScale n)*saving b (argumentScale n c))
    (B*Δ*Real.sqrt (volumeScale n)*(radius (argumentScale n c))^(2*k+1)*T^(k+2)*afeDecay L q T d n)
    (by positivity) (by positivity) (ratios n c) (ratios_pos n hc)
    (fun m => ‖𝓕 (ShortDyadicWeight.weight χ T Δ d c n b) (latticePoint 3 c⁻¹ m)‖)
    (fun m => norm_nonneg _)
    (fun m => hAb q χ T Δ d c n hΔ hDT hd hc b _)
    (fun m => (hBb q χ T Δ d c n hΔ hDT hd hc b m).trans_eq (by ring))
  refine ⟨hb.1,hb.2.trans ?_⟩
  have hp := AFEInterpolationPowers.identity hk hA hB hD hT hH hR hS hE
  rw [show W*(A*Δ*T*Real.sqrt (volumeScale n)*saving b (argumentScale n c))^(1-3/(k:ℝ))*
      (B*Δ*Real.sqrt (volumeScale n)*(radius (argumentScale n c))^(2*k+1)*T^(k+2)*afeDecay L q T d n)^(3/(k:ℝ))=
      W*((A*Δ*T*Real.sqrt (volumeScale n)*saving b (argumentScale n c))^(1-3/(k:ℝ))*
      (B*Δ*Real.sqrt (volumeScale n)*(radius (argumentScale n c))^(2*k+1)*T^(k+2)*afeDecay L q T d n)^(3/(k:ℝ))) by ring,hp]
  have hwid : (∏i : Fin 3,(1+1/ratios n c i))=∏i : Fin 3,(1+c/scales n i) := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [ratios,one_div,inv_div]
  rw [hwid]
  ring_nf
  exact le_rfl

/-- The literal normalized complete character sum is included in the absolutely summed bound. -/
theorem exists_term_sum_bound (L : ℝ) (hL : 0<L) (k : ℕ) (hk : 3<k) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T Δ d : ℝ) (n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → ∀b : Bool,
      Summable (fun m => ‖ShortDyadicPoisson.term (r:=r) χ T Δ d n b m‖) ∧
      (∑'m,‖ShortDyadicPoisson.term (r:=r) χ T Δ d n b m‖)≤
        C*Real.sqrt (volumeScale n)*Δ*T^(4+3/(k:ℝ))*
          (radius (argumentScale n ((q*r:ℕ):ℝ)))^(6+3/(k:ℝ))*
            (saving b (argumentScale n ((q*r:ℕ):ℝ)))^(1-3/(k:ℝ))*(afeDecay L q T d n)^(3/(k:ℝ))*∏i,(1+((q*r:ℕ):ℝ)/scales n i) := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_sum_bound L hL k hk
  refine ⟨C,hC,?_⟩
  intro q r _ _ χ T Δ d n hΔ hDT hd b
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  obtain ⟨hs,hh⟩ := hb q χ T Δ d ((q*r:ℕ):ℝ) n hΔ hDT hd hc b
  have hbound (m : Fin 3 → ℤ) := ShortCompleteSumBound.norm_term_le (r:=r) χ T Δ d n b m
  have hst := hs.of_nonneg_of_le (fun m => norm_nonneg _) hbound
  exact ⟨hst,(hst.tsum_le_tsum hbound hs).trans hh⟩

/-- Exact finite original primal sum; no sign octant, coordinate plane or frequency tail is removed. -/
theorem exists_primal_bound (L : ℝ) (hL : 0<L) (k : ℕ) (hk : 3<k) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T Δ d : ℝ) (n : DyadicSeries.Scale),
      1≤Δ → Δ^2≤T → 0<d → ∀b : Bool,
      ‖∑m ∈ ShortDyadicPoisson.primalWindow n,ShortDyadicPoisson.primal (r:=r) χ T Δ d n b m‖≤
        C*Real.sqrt (volumeScale n)*Δ*T^(4+3/(k:ℝ))*
          (radius (argumentScale n ((q*r:ℕ):ℝ)))^(6+3/(k:ℝ))*
            (saving b (argumentScale n ((q*r:ℕ):ℝ)))^(1-3/(k:ℝ))*(afeDecay L q T d n)^(3/(k:ℝ))*∏i,(1+((q*r:ℕ):ℝ)/scales n i) := by
  obtain ⟨C,hC,hb⟩ := exists_term_sum_bound L hL k hk
  refine ⟨C,hC,?_⟩
  intro q r _ _ χ T Δ d n hΔ hDT hd b
  obtain ⟨hs,hh⟩ := hb q r χ T Δ d n hΔ hDT hd b
  rw [ShortDyadicPoisson.finite_poisson χ T (zero_lt_one.trans_le hΔ) hd n b]
  exact (norm_tsum_le_tsum_norm hs).trans hh

end DirichletWeylBound.ShortAFEFrequencySum
