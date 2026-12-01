module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicDyadicTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicDualIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicAllYIntegral
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- The untruncated five-variable nonprincipal integral, dominated by the genuine
scalar tail and a quadratic transverse envelope. No principal term is included. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2<a) (hε : 0<ε) (hε1 : ε≤1) :
    ∃C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (ρ : Fin 4 → ℝ),(∀i,a≤ρ i) →
      ∀K : Space×ℝ → ℂ,Continuous K → ∀g : Space → ℝ,(∀t,0≤g t) →
      ∀B W : ℝ,1≤W → Integrable (fun t : Space => (1+‖t‖)^2*g t) →
      (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,‖K (t,y)‖≤g t/(1+|y|/W)^4) →
      Integrable (fun p : Space×ℝ => K p*SignedHDual.nonprincipal χ w (shift ρ p.1 p.2)) ∧
      (∫p : Space×ℝ,‖K p*SignedHDual.nonprincipal χ w (shift ρ p.1 p.2)‖)≤
        C*B*(q:ℝ)^(3/2+ε)*W^(1+ε) := by
  obtain ⟨Cm,hCm,hmean⟩ := AnisotropicDualSlice.exists_mean_bound hA hprime a ε ha hε hε1
  refine ⟨(64/3)*Cm,by positivity,?_⟩
  intro q _ hq χ hχ w ρ hρ K hK g hg B W hW hgi hgB hfg
  let G : Space×ℝ → ℂ := fun p=>K p*SignedHDual.nonprincipal χ w (shift ρ p.1 p.2)
  have hd : Continuous (fun p : Space×ℝ => SignedHDual.nonprincipal χ w (shift ρ p.1 p.2)) := by
    simpa only [shift_slice] using EnvelopedDualIntegral.continuous_joint hq χ hχ w ρ
      (fun i=>ha.trans_le (hρ i))
  have hc : Continuous G := hK.mul hd
  let C₀ : ℝ := (64/3)*Cm*(q:ℝ)^(3/2+ε)*W^(1+ε)
  have hC₀ : 0≤C₀ := by dsimp [C₀];positivity
  have hs (t : Space) : Integrable (fun y : ℝ=>G (t,y)) ∧
      (∫y : ℝ,‖G (t,y)‖)≤C₀*((1+‖t‖)^2*g t) := by
    have hm (R : ℝ) (hR : 1≤R) :
        (∫y in Icc (-R) R,‖SignedHDual.nonprincipal χ w (shift ρ t y)‖)≤
          (Cm*(q:ℝ)^(3/2+ε)*(1+‖t‖)^2)*R^(1+ε) :=
      (hmean q hq χ hχ w ρ hρ t R hR).trans_eq (by ring)
    obtain ⟨hi,hb⟩ := AnisotropicDyadicTail.integrable_bound hε1 hW (hg t) (by positivity)
      ((hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (hd.comp (continuous_const.prodMk continuous_id)) hm (by
        intro y
        change ‖K (t,y)*SignedHDual.nonprincipal χ w (shift ρ t y)‖≤_
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hfg t y) (norm_nonneg _)).trans_eq (by dsimp only [Function.comp_def,id_eq];ring))
    exact ⟨hi,hb.trans_eq (by dsimp [C₀];ring)⟩
  have hn : Integrable (fun t : Space=>∫y : ℝ,‖G (t,y)‖) := by
    apply (hgi.const_mul C₀).mono' hc.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [] with t
    rw [Real.norm_of_nonneg (integral_nonneg (fun y=>norm_nonneg _))]
    exact (hs t).2
  have hG : Integrable G := (integrable_prod_iff hc.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall (fun t=>(hs t).1),hn⟩
  refine ⟨hG,?_⟩
  change (∫p : Space×ℝ,‖G p‖ ∂volume.prod volume)≤_
  rw [integral_prod _ hG.norm]
  calc
    _ ≤ ∫t : Space,C₀*((1+‖t‖)^2*g t) := integral_mono hn (hgi.const_mul C₀) (fun t=>(hs t).2)
    _ = C₀*(∫t : Space,(1+‖t‖)^2*g t) := integral_const_mul _ _
    _ ≤ C₀*B := mul_le_mul_of_nonneg_left hgB hC₀
    _ = _ := by dsimp [C₀];ring

end DirichletWeylBound.AnisotropicAllYIntegral
