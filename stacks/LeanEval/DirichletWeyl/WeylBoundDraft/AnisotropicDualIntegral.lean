module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicHExchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicDualSlice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicDualIntegral
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- The genuine nonprincipal five-variable inverse-Mellin contribution. -/
def dual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ) (V U : ℝ) : ℂ :=
  (V:ℂ)⁻¹*((2*Real.pi:ℝ)^4:ℂ)⁻¹ * ∫p : Space×ℝ,
    kernel q L F σ p.1 p.2*SignedHDual.nonprincipal χ w (shift σ p.1 p.2) ∂AnisotropicHExchange.measure U

lemma continuous_kernel (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ)
    (hF : Continuous (fun p : Space×ℝ => F (verticalLine σ p.1) p.2)) :
    Continuous (fun p : Space×ℝ => kernel q L F σ p.1 p.2) := by
  have hc : Continuous (fun p : Space×ℝ => (q:ℂ)^(-(p.2:ℂ)*I)*MellinScaling.factor L (verticalLine σ p.1)) := by
    unfold MellinScaling.factor verticalLine
    fun_prop
  have h : Continuous (fun p : Space×ℝ => F (verticalLine σ p.1) p.2*
      ((q:ℂ)^(-(p.2:ℂ)*I)*MellinScaling.factor L (verticalLine σ p.1))) := hF.mul hc
  simpa only [kernel,mul_assoc] using h

lemma continuous_kernel_slice (q : ℕ) [NeZero q] (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ)
    (hF : Continuous (fun p : Space×ℝ => F (verticalLine σ p.1) p.2)) (t : Space) :
    Continuous (fun y : ℝ => kernel q L F σ t y) := by
  change Continuous ((fun p : Space×ℝ => kernel q L F σ p.1 p.2) ∘ (fun y : ℝ => (t,y)))
  exact (continuous_kernel q L F σ hF).comp (continuous_const.prodMk continuous_id)

/-- Full Tonelli/Fubini domination from a transverse amplitude envelope. No derivatives in y
are included in its weighted mass, and the U^(1+epsilon) factor is explicit. -/
theorem exists_integral_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2<a) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (σ : Fin 4 → ℝ),(∀i,a≤σ i) → ∀ (L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀ (F : Amplitude),Continuous (fun p : Space×ℝ => F (verticalLine σ p.1) p.2) →
      ∀ (g : Space → ℝ),(∀t,0≤g t) → ∀ (B U : ℝ),1≤U →
      Integrable (fun t : Space => (1+‖t‖)^2*g t) →
      (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,y∈Icc (-U) U → ‖F (verticalLine σ t) y‖≤g t) →
      Integrable (fun p : Space×ℝ => kernel q L F σ p.1 p.2*
        SignedHDual.nonprincipal χ w (shift σ p.1 p.2)) (AnisotropicHExchange.measure U) ∧
      (∫p : Space×ℝ,‖kernel q L F σ p.1 p.2*SignedHDual.nonprincipal χ w (shift σ p.1 p.2)‖
        ∂AnisotropicHExchange.measure U)≤C*B*(∏i,L i^(σ i))*(q:ℝ)^(3/2+ε)*U^(1+ε) := by
  obtain ⟨C,hC,hmean⟩ := AnisotropicDualSlice.exists_mean_bound hA hprime a ε ha hε hε1
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ w σ hσ L hL F hF g hg B U hU hgi hgB hfg
  let D : ℝ := ∏i,L i^(σ i)
  have hD : 0≤D := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _)
  let G : Space×ℝ → ℂ := fun p => kernel q L F σ p.1 p.2*SignedHDual.nonprincipal χ w (shift σ p.1 p.2)
  let K : ℝ := C*D*(q:ℝ)^(3/2+ε)*U^(1+ε)
  have hK : 0≤K := by dsimp [K];positivity
  have hslice (t : Space) : IntegrableOn (fun y => G (t,y)) (Icc (-U) U) ∧
      (∫y in Icc (-U) U,‖G (t,y)‖)≤K*((1+‖t‖)^2*g t) := by
    have hk : Continuous (fun y : ℝ => kernel q L F σ t y) :=
      continuous_kernel_slice q L F σ hF t
    obtain ⟨hi,hb⟩ := AnisotropicDualSlice.amplitude_norm_le hq χ hχ w σ
      (fun i => ha.trans_le (hσ i)) t U (g t*D) _ (mul_nonneg (hg t) hD)
      (hmean q hq χ hχ w σ hσ t U hU) (g:=fun y => kernel q L F σ t y) hk.aestronglyMeasurable (by
        intro y hy
        rw [norm_kernel q L hL]
        exact mul_le_mul_of_nonneg_right (hfg t y hy) hD)
    refine ⟨hi,hb.trans_eq ?_⟩
    dsimp [K];ring
  have hc : Continuous G := (continuous_kernel q L F σ hF).mul (by
    simpa only [shift_slice] using EnvelopedDualIntegral.continuous_joint hq χ hχ w σ
      (fun i => ha.trans_le (hσ i)))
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

end DirichletWeylBound.AnisotropicDualIntegral
