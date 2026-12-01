module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipal
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- The principal contribution is kept separately on its initial line. -/
def principal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ) (V U : ℝ) : ℂ :=
  (V:ℂ)⁻¹*((2*Real.pi:ℝ)^4:ℂ)⁻¹ * ∫p : Space×ℝ,
    kernel q L F σ p.1 p.2*DualAllPrimes.principal χ (shift σ p.1 p.2) ∂AnisotropicHExchange.measure U

lemma continuous_principal {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (σ : Fin 4 → ℝ) (hσ : ∀i,1<σ i) :
    Continuous (fun p : Space×ℝ => DualAllPrimes.principal χ (shift σ p.1 p.2)) := by
  have hv : Continuous (fun p : Space×ℝ => shift σ p.1 p.2) := by
    simp only [shift_slice,DualLProduct.verticalSlice]
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  apply (DualAllPrimes.differentiableAt_principal hq χ hχ _ ?_ ?_).continuousAt.comp hv.continuousAt
  · intro i
    rw [shift_re]
    linarith [hσ i]
  · intro i he
    have h := congrArg Complex.re he
    simp only [shift_re,one_re] at h
    linarith [hσ i]

/-- The small-U principal line has an unconditional q^epsilon bound with explicit 2U/V.
This does not discard the principal residues of a later contour shift. -/
theorem exists_bound (a ε : ℝ) (ha : 1<a) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (σ : Fin 4 → ℝ),(∀i,a≤σ i) →
      ∀ (L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀ (F : Amplitude),Continuous (fun p : Space×ℝ => F (verticalLine σ p.1) p.2) →
      ∀ (g : Space → ℝ),(∀t,0≤g t) → ∀ (B V U : ℝ),0<V → 0≤U →
      Integrable (fun t : Space => (1+‖t‖)^2*g t) →
      (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,y∈Icc (-U) U → ‖F (verticalLine σ t) y‖≤g t) →
      Integrable (fun p : Space×ℝ => kernel q L F σ p.1 p.2*
        DualAllPrimes.principal χ (shift σ p.1 p.2)) (AnisotropicHExchange.measure U) ∧
      ‖principal χ L F σ V U‖≤C*B*(∏i,L i^(σ i))*(q:ℝ)^ε*U/V := by
  obtain ⟨C,hC,hb⟩ := DualAllPrimes.exists_principal_bound a ε ha hε
  refine ⟨2*C/((2*π)^4),by positivity,?_⟩
  intro q _ hq χ hχ σ hσ L hL F hF g hg B V U hV hU hgi hgB hfg
  obtain ⟨hFi,hFB⟩ := AnisotropicEnvelope.integrable_norm_le F σ g hg B U hU hF hgi hgB hfg
  let D : ℝ := ∏i,L i^(σ i)
  have hD : 0≤D := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _)
  let K : ℝ := D*(C*(q:ℝ)^ε)
  have hK : 0≤K := by dsimp [K];positivity
  let G : Space×ℝ → ℂ := fun p => kernel q L F σ p.1 p.2*DualAllPrimes.principal χ (shift σ p.1 p.2)
  have hp (p : Space×ℝ) : ‖G p‖≤K*‖F (verticalLine σ p.1) p.2‖ := by
    dsimp [G,K,D]
    rw [norm_mul,norm_kernel q L hL]
    calc
      _ ≤ (‖F (verticalLine σ p.1) p.2‖*(∏i,L i^(σ i)))*(C*(q:ℝ)^ε) := by
        gcongr
        exact hb q hq χ hχ _ (by intro i;simpa only [shift_re] using hσ i)
      _ = _ := by ring
  have hc : Continuous G := (AnisotropicDualIntegral.continuous_kernel q L F σ hF).mul
    (continuous_principal hq χ hχ σ (fun i => ha.trans_le (hσ i)))
  have hn : ‖∫p : Space×ℝ,G p ∂AnisotropicHExchange.measure U‖≤K*(2*U*B) := by
    calc
      _ ≤ ∫p : Space×ℝ,K*‖F (verticalLine σ p.1) p.2‖ ∂AnisotropicHExchange.measure U :=
        norm_integral_le_of_norm_le (hFi.norm.const_mul K) (Filter.Eventually.of_forall hp)
      _ = K*(∫p : Space×ℝ,‖F (verticalLine σ p.1) p.2‖ ∂AnisotropicHExchange.measure U) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hFB hK
  refine ⟨(hFi.norm.const_mul K).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hp),?_⟩
  calc
    ‖principal χ L F σ V U‖=V⁻¹*((2*π)^4)⁻¹*‖∫p : Space×ℝ,G p ∂AnisotropicHExchange.measure U‖ := by
      simp only [principal,G,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hV,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ V⁻¹*((2*π)^4)⁻¹*(K*(2*U*B)) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by dsimp [K,D];ring

end DirichletWeylBound.AnisotropicPrincipal
