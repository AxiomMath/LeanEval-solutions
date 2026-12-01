module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalRightError
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicNonprincipalSpectrumError

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicBothSpectrumErrors
open Complex Real MeasureTheory ProductMellin

/-- Both genuine initial-contour errors consume the SAME actual fourth-weighted R mass.
The prime-field input is required only for the nonprincipal part. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (c : ℝ) (hc : 0<c) : ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀w : (ZMod q)ˣ,∀σ : Fin 4 → ℝ,
    (∀i,1+c≤σ i) → ∀R : Space 4 → ℂ,
    Integrable (fun t => (1+‖verticalLine σ t‖)^4*‖R t‖) →
    ‖AnisotropicPrincipalProfile.error χ R σ‖+‖AnisotropicProfileError.error χ w R σ‖≤
      C*(q:ℝ)^6*(∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R t‖) := by
  obtain ⟨Cp,hCp,hp⟩ := AnisotropicPrincipalRightError.exists_bound (1+c) 1 (by linarith) (by norm_num)
  obtain ⟨Cn,hCn,hn⟩ := AnisotropicNonprincipalSpectrumError.exists_bound hA hprime 1 (1/2)
    (by norm_num) (by norm_num)
  refine ⟨Cp+Cn,by positivity,?_⟩
  intro q iq hq χ hχ w σ hσ R hi
  have hp' := hp q hq χ hχ σ hσ R hi
  have hn' := hn q hq χ hχ w σ (fun i => by linarith [hσ i]) R hi
  norm_num only [show (11/2+(1/2):ℝ)=6 by norm_num,Real.rpow_ofNat] at hn'
  rw [Real.rpow_one] at hp'
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hq6 : (q:ℝ)≤(q:ℝ)^6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1≤6 by norm_num)
  have hm : 0≤∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R t‖ := integral_nonneg (fun _=>by positivity)
  have hp'' := hp'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq6 hCp.le) hm)
  change _≤Cn*(q:ℝ)^6*(∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R t‖) at hn'
  calc
    _ ≤ Cp*(q:ℝ)^6*(∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R t‖)+
        Cn*(q:ℝ)^6*(∫t : Space 4,(1+‖verticalLine σ t‖)^4*‖R t‖) := add_le_add hp'' hn'
    _ = _ := by ring

end DirichletWeylBound.AnisotropicBothSpectrumErrors
