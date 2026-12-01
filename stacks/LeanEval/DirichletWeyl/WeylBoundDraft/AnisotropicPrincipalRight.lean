module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalRight
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

lemma continuous_joint {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {c : ℝ} (hc : 0<c) :
    Continuous (fun p : Space×ℝ=>DualAllPrimes.principal χ (shift (fun _=>1+c) p.1 p.2)) := by
  have hv : Continuous (fun p : Space×ℝ=>shift (fun _=>1+c) p.1 p.2) := by
    simp only [shift_slice,DualLProduct.verticalSlice]
    fun_prop
  apply continuous_iff_continuousAt.mpr
  intro p
  apply (DualAllPrimes.differentiableAt_principal hq χ hχ _ ?_ ?_).continuousAt.comp hv.continuousAt
  · intro i;rw [shift_re];linarith
  · intro i he
    have h := congrArg Complex.re he
    rw [shift_re] at h
    simp only [one_re] at h
    linarith

/-- Direct right-line domination uses only unweighted transverse L1 mass and the exact y length. -/
theorem exists_integral_bound (c ε : ℝ) (hc : 0<c) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀L : Fin 4→ℝ,(∀i,0<L i) →
      ∀F : Amplitude,Continuous (fun p : Space×ℝ=>F (verticalLine (fun _=>1+c) p.1) p.2) →
      ∀g : Space→ℝ,(∀t,0≤g t) → Integrable g → ∀B U : ℝ,0≤U →
      (∫t : Space,g t)≤B →
      (∀t y,y∈Icc (-U) U → ‖F (verticalLine (fun _=>1+c) t) y‖≤g t) →
      Integrable (fun p : Space×ℝ=>kernel q L F (fun _=>1+c) p.1 p.2*
        DualAllPrimes.principal χ (shift (fun _=>1+c) p.1 p.2)) (AnisotropicHExchange.measure U) ∧
      (∫p : Space×ℝ,‖kernel q L F (fun _=>1+c) p.1 p.2*
        DualAllPrimes.principal χ (shift (fun _=>1+c) p.1 p.2)‖ ∂AnisotropicHExchange.measure U)≤
        C*B*(∏i,L i^(1+c))*(q:ℝ)^ε*U := by
  obtain ⟨D,hD,hd⟩ := DualAllPrimes.exists_principal_bound (1+c) ε (by linarith) hε
  refine ⟨2*D,by positivity,?_⟩
  intro q _ hq χ hχ L hL F hF g hg hgi B U hU hgB hfg
  let G : Space×ℝ→ℂ := fun p=>kernel q L F (fun _=>1+c) p.1 p.2*
    DualAllPrimes.principal χ (shift (fun _=>1+c) p.1 p.2)
  let K : ℝ := D*(∏i,L i^(1+c))*(q:ℝ)^ε
  have hprod : 0≤∏i,L i^(1+c) := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _)
  have hK : 0≤K := by dsimp [K];positivity
  have hG : Continuous G := (AnisotropicDualIntegral.continuous_kernel q L F _ hF).mul
    (continuous_joint hq χ hχ hc)
  have hpoint (t : Space) (y : ℝ) (hy : y∈Icc (-U) U) : ‖G (t,y)‖≤K*g t := by
    dsimp [G]
    rw [norm_mul,norm_kernel q L hL]
    have hh := hd q hq χ hχ (shift (fun _=>1+c) t y) (fun i=>by rw [shift_re])
    calc
      _ ≤ (g t*(∏i,L i^(1+c)))*(D*(q:ℝ)^ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hfg t y hy) hprod) hh (norm_nonneg _)
          (mul_nonneg (hg t) hprod)
      _ = _ := by dsimp [K];ring
  have hslice (t : Space) : IntegrableOn (fun y=>G (t,y)) (Icc (-U) U) ∧
      (∫y in Icc (-U) U,‖G (t,y)‖)≤(2*U*K)*g t := by
    have hi : IntegrableOn (fun y=>G (t,y)) (Icc (-U) U) :=
      (hG.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    refine ⟨hi,?_⟩
    calc
      _ ≤ ∫y in Icc (-U) U,K*g t := setIntegral_mono_on hi.norm (integrable_const _) measurableSet_Icc (hpoint t)
      _ = _ := by
        rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith)]
        simp only [smul_eq_mul]
        ring
  have hm : AEStronglyMeasurable G (AnisotropicHExchange.measure U) := hG.aestronglyMeasurable
  have hn : Integrable (fun t : Space=>∫y in Icc (-U) U,‖G (t,y)‖) := by
    apply (hgi.const_mul (2*U*K)).mono' hm.norm.integral_prod_right'
    filter_upwards [] with t
    rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
    exact (hslice t).2
  have hi : Integrable G (AnisotropicHExchange.measure U) :=
    (integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall (fun t=>(hslice t).1),hn⟩
  refine ⟨hi,?_⟩
  change (∫p : Space×ℝ,‖G p‖ ∂AnisotropicHExchange.measure U)≤_
  rw [AnisotropicHExchange.measure,integral_prod _ hi.norm]
  calc
    _ ≤ ∫t : Space,(2*U*K)*g t := integral_mono hn (hgi.const_mul _) (fun t=>(hslice t).2)
    _ = (2*U*K)*(∫t : Space,g t) := integral_const_mul _ _
    _ ≤ (2*U*K)*B := mul_le_mul_of_nonneg_left hgB (by positivity)
    _ = _ := by dsimp [K];ring

/-- The original inverse transform keeps its 1/V gain, including the small-U branch. -/
theorem exists_bound (c ε : ℝ) (hc : 0<c) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀L : Fin 4→ℝ,(∀i,0<L i) →
      ∀F : Amplitude,Continuous (fun p : Space×ℝ=>F (verticalLine (fun _=>1+c) p.1) p.2) →
      ∀g : Space→ℝ,(∀t,0≤g t) → Integrable g → ∀B V U : ℝ,0<V → 0≤U →
      (∫t : Space,g t)≤B →
      (∀t y,y∈Icc (-U) U → ‖F (verticalLine (fun _=>1+c) t) y‖≤g t) →
      ‖AnisotropicPrincipal.principal χ L F (fun _=>1+c) V U‖≤
        C*B*(∏i,L i^(1+c))*(q:ℝ)^ε*U/V := by
  obtain ⟨C,hC,hb⟩ := exists_integral_bound c ε hc hε
  refine ⟨C/((2*π)^4),by positivity,?_⟩
  intro q _ hq χ hχ L hL F hF g hg hgi B V U hV hU hgB hfg
  obtain ⟨hi,hbound⟩ := hb q hq χ hχ L hL F hF g hg hgi B U hU hgB hfg
  have hnorm := (norm_integral_le_integral_norm _).trans hbound
  calc
    _ = V⁻¹*((2*π)^4)⁻¹*‖∫p : Space×ℝ,
        kernel q L F (fun _=>1+c) p.1 p.2*DualAllPrimes.principal χ (shift (fun _=>1+c) p.1 p.2)
          ∂AnisotropicHExchange.measure U‖ := by
      simp only [AnisotropicPrincipal.principal,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hV,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ V⁻¹*((2*π)^4)⁻¹*(C*B*(∏i,L i^(1+c))*(q:ℝ)^ε*U) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AnisotropicPrincipalRight
