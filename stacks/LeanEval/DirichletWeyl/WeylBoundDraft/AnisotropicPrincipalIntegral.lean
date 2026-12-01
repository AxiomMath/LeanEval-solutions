module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalSlice
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalIntegral
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- Full Tonelli/Fubini domination from a transverse amplitude envelope. No derivatives in y
are included in its weighted mass, and the U^(1+epsilon) factor is explicit. -/
theorem exists_integral_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀ (F : Amplitude),Continuous (fun p : Space×ℝ => F (verticalLine (fun _=>1-c) p.1) p.2) →
      ∀ (g : Space → ℝ),(∀t,0≤g t) → ∀ (B U : ℝ),1≤U →
      Integrable (fun t : Space => (1+‖t‖)^2*g t) →
      (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,y∈Icc (-U) U → ‖F (verticalLine (fun _=>1-c) t) y‖≤g t) →
      Integrable (fun p : Space×ℝ => kernel q L F (fun _=>1-c) p.1 p.2*
        DualAllPrimes.principal χ (shift (fun _=>1-c) p.1 p.2)) (AnisotropicHExchange.measure U) ∧
      (∫p : Space×ℝ,‖kernel q L F (fun _=>1-c) p.1 p.2*DualAllPrimes.principal χ (shift (fun _=>1-c) p.1 p.2)‖
        ∂AnisotropicHExchange.measure U)≤C*B*(∏i,L i^((1-c)))*(q:ℝ)^(c+ε)*U^(1+ε) := by
  obtain ⟨C,hC,hmean⟩ := AnisotropicPrincipalSlice.exists_mean_bound c ε hc hc2 hε hε1
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F hF g hg B U hU hgi hgB hfg
  let D : ℝ := ∏i,L i^((1-c))
  have hD : 0≤D := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _)
  let G : Space×ℝ → ℂ := fun p => kernel q L F (fun _=>1-c) p.1 p.2*DualAllPrimes.principal χ (shift (fun _=>1-c) p.1 p.2)
  let K : ℝ := C*D*(q:ℝ)^(c+ε)*U^(1+ε)
  have hK : 0≤K := by dsimp [K];positivity
  have hslice (t : Space) : IntegrableOn (fun y => G (t,y)) (Icc (-U) U) ∧
      (∫y in Icc (-U) U,‖G (t,y)‖)≤K*((1+‖t‖)^2*g t) := by
    have hk : Continuous (fun y : ℝ => kernel q L F (fun _=>1-c) t y) :=
      AnisotropicDualIntegral.continuous_kernel_slice q L F (fun _=>1-c) hF t
    obtain ⟨hi,hb⟩ := AnisotropicPrincipalSlice.amplitude_norm_le hq χ hχ c hc hc2 t U (g t*D) _ (mul_nonneg (hg t) hD)
      (hmean q hq χ hχ t U hU) (g:=fun y => kernel q L F (fun _=>1-c) t y) hk.aestronglyMeasurable (by
        intro y hy
        rw [norm_kernel q L hL]
        exact mul_le_mul_of_nonneg_right (hfg t y hy) hD)
    refine ⟨hi,hb.trans_eq ?_⟩
    dsimp [K];ring
  have hc : Continuous G := (AnisotropicDualIntegral.continuous_kernel q L F (fun _=>1-c) hF).mul
    (AnisotropicPrincipalSlice.continuous_joint hq χ hχ c hc hc2)
  have hm : AEStronglyMeasurable G (AnisotropicHExchange.measure U) := hc.aestronglyMeasurable
  have hn : Integrable (fun t : Space => ∫y in Icc (-U) U,‖G (t,y)‖) := by
    apply (hgi.const_mul K).mono' hm.norm.integral_prod_right'
    filter_upwards [] with t
    rw [Real.norm_of_nonneg (integral_nonneg (fun y => norm_nonneg _))]
    exact (hslice t).2
  have hG : Integrable G (AnisotropicHExchange.measure U) :=
    (integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall (fun t => (hslice t).1),hn⟩
  refine ⟨hG,?_⟩
  change (∫p : Space×ℝ,‖G p‖ ∂AnisotropicHExchange.measure U)≤_
  rw [AnisotropicHExchange.measure,integral_prod _ hG.norm]
  calc
    _ ≤ ∫t : Space,K*((1+‖t‖)^2*g t) := integral_mono hn (hgi.const_mul K) (fun t => (hslice t).2)
    _ = K*(∫t : Space,(1+‖t‖)^2*g t) := integral_const_mul _ _
    _ ≤ K*B := mul_le_mul_of_nonneg_left hgB hK
    _ = _ := by dsimp [K,D];ring

/-- The inverse transform retains the full 1/V gain. The only envelope mass is transverse;
the actual amplitude envelope is a visible premise, with no prime-field bound required. -/
theorem exists_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀ (F : Amplitude),Continuous (fun p : Space×ℝ => F (verticalLine (fun _=>1-c) p.1) p.2) →
      ∀ (g : Space → ℝ),(∀t,0≤g t) → ∀ (B V U : ℝ),0<V → 1≤U →
      Integrable (fun t : Space => (1+‖t‖)^2*g t) →
      (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,y∈Icc (-U) U → ‖F (verticalLine (fun _=>1-c) t) y‖≤g t) →
      ‖AnisotropicPrincipal.principal χ L F (fun _=>1-c) V U‖≤C*B*(∏i,L i^((1-c)))*(q:ℝ)^(c+ε)*U^(1+ε)/V := by
  obtain ⟨C,hC,hb⟩ := exists_integral_bound c ε hc hc2 hε hε1
  refine ⟨C/((2*π)^4),by positivity,?_⟩
  intro q _ hq χ hχ L hL F hF g hg B V U hV hU hgi hgB hfg
  obtain ⟨hi,hbound⟩ := hb q hq χ hχ L hL F hF g hg B U hU hgi hgB hfg
  have hnorm := (norm_integral_le_integral_norm _).trans hbound
  calc
    ‖AnisotropicPrincipal.principal χ L F (fun _=>1-c) V U‖ = V⁻¹*((2*π)^4)⁻¹*‖∫p : Space×ℝ,
        kernel q L F (fun _=>1-c) p.1 p.2*DualAllPrimes.principal χ (shift (fun _=>1-c) p.1 p.2) ∂AnisotropicHExchange.measure U‖ := by
      simp only [AnisotropicPrincipal.principal,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hV,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ V⁻¹*((2*π)^4)⁻¹*(C*B*(∏i,L i^((1-c)))*(q:ℝ)^(c+ε)*U^(1+ε)) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AnisotropicPrincipalIntegral
