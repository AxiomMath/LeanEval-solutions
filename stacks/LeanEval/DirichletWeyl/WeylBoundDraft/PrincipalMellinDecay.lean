module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProfile
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalMellinDecay
open Complex Real MeasureTheory ProductMellin

/-- The complete original principal contour needs only five radial Mellin powers. -/
theorem exists_bound (a ε : ℝ) (ha : 1<a) (hε : 0<ε) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ρ : Fin 4→ℝ,(∀i,a≤ρ i) → ∀F : Space 4→ℂ,∀B : ℝ,0≤B →
      (∀t,(1+‖t‖)^5*‖F t‖≤B) →
      ‖AnisotropicPrincipalProfile.error χ F ρ‖≤C*B*(q:ℝ)^ε := by
  obtain ⟨D,hD,hd⟩ := DualAllPrimes.exists_principal_bound a ε ha hε
  let g : Space 4→ℝ := fun t=>(1+‖t‖)^(-5:ℝ)
  have hg : Integrable g := integrable_one_add_norm (by norm_num : (Module.finrank ℝ (Space 4):ℝ)<5)
  let V : ℝ := (∫t : Space 4,g t)+1
  have hV : 0<V := by
    have hh : 0≤∫t : Space 4,g t := integral_nonneg (fun _=>Real.rpow_nonneg (by positivity) _)
    dsimp [V];linarith
  refine ⟨D*V/(2*π)^4,by positivity,?_⟩
  intro q _ hq χ hχ ρ hρ F B hB hb
  have hpoint (t : Space 4) : ‖F t*DualAllPrimes.principal χ (verticalLine ρ t)‖≤D*B*(q:ℝ)^ε*g t := by
    have hf : ‖F t‖≤B*g t := by
      dsimp [g]
      rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,←div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hb t)
    have hp := hd q hq χ hχ (verticalLine ρ t) (by
      simpa only [verticalLine,ofReal_re,add_re,mul_re,I_re,I_im,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] using hρ)
    rw [norm_mul]
    exact (mul_le_mul hf hp (norm_nonneg _) (mul_nonneg hB (Real.rpow_nonneg (by positivity) _))).trans_eq (by ring)
  have hi := norm_integral_le_of_norm_le (hg.const_mul (D*B*(q:ℝ)^ε)) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hi
  calc
    _ = ((2*π)^4)⁻¹*‖∫t : Space 4,F t*DualAllPrimes.principal χ (verticalLine ρ t)‖ := by
      simp only [AnisotropicPrincipalProfile.error,norm_mul,norm_inv,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ ((2*π)^4)⁻¹*(D*B*(q:ℝ)^ε*(∫t : Space 4,g t)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ ((2*π)^4)⁻¹*(D*B*(q:ℝ)^ε*V) := by dsimp [V];gcongr;linarith
    _ = _ := by ring

end DirichletWeylBound.PrincipalMellinDecay
