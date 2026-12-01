module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicDualIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicDualBound
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin AnisotropicDualIntegral

/-- The inverse transform retains the full 1/V gain. The only envelope mass is transverse;
the prime-field bound and actual amplitude envelope are separately visible premises. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2<a) (hε : 0<ε) (hε1 : ε≤1) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (σ : Fin 4 → ℝ),(∀i,a≤σ i) → ∀ (L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀ (F : Amplitude),Continuous (fun p : Space×ℝ => F (verticalLine σ p.1) p.2) →
      ∀ (g : Space → ℝ),(∀t,0≤g t) → ∀ (B V U : ℝ),0<V → 1≤U →
      Integrable (fun t : Space => (1+‖t‖)^2*g t) →
      (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,y∈Icc (-U) U → ‖F (verticalLine σ t) y‖≤g t) →
      ‖dual χ w L F σ V U‖≤C*B*(∏i,L i^(σ i))*(q:ℝ)^(3/2+ε)*U^(1+ε)/V := by
  obtain ⟨C,hC,hb⟩ := exists_integral_bound hA hprime a ε ha hε hε1
  refine ⟨C/((2*π)^4),by positivity,?_⟩
  intro q _ hq χ hχ w σ hσ L hL F hF g hg B V U hV hU hgi hgB hfg
  obtain ⟨hi,hbound⟩ := hb q hq χ hχ w σ hσ L hL F hF g hg B U hU hgi hgB hfg
  have hnorm := (norm_integral_le_integral_norm _).trans hbound
  calc
    ‖dual χ w L F σ V U‖ = V⁻¹*((2*π)^4)⁻¹*‖∫p : Space×ℝ,
        kernel q L F σ p.1 p.2*SignedHDual.nonprincipal χ w (shift σ p.1 p.2) ∂AnisotropicHExchange.measure U‖ := by
      simp only [dual,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hV,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ V⁻¹*((2*π)^4)⁻¹*(C*B*(∏i,L i^(σ i))*(q:ℝ)^(3/2+ε)*U^(1+ε)) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AnisotropicDualBound
