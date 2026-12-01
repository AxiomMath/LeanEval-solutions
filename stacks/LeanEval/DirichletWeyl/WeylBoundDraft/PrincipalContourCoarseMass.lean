module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.PrincipalContourCoarseMass
open ProductMellin AnisotropicHMellin AnisotropicPrincipalErrorIntegral PrincipalContourRadial

/-- On the fixed small strip the literal two-endpoint mass has a uniform radial bound. -/
lemma small_bound (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c E : ℝ) (hc : 0≤c) (hE : 0≤E)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^14*‖F (verticalLine ρ t) y‖≤E) :
    (∫y in Icc (-2:ℝ) 2,PrincipalContourMass.smallSlice L F c y)≤
      8*CoordinatePrincipalRadial.coefficient L (1-c) (1+c) 2 E*oneMass*threeMass := by
  have hb' : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+0)*‖F (verticalLine ρ t) y‖≤E := hb
  have hi := PrincipalContourMass.smallSlice_integrable L hL F c E 0 hc hE hF hb' 2
  let C := 2*CoordinatePrincipalRadial.coefficient L (1-c) (1+c) 2 E*oneMass*threeMass
  have hC : IntegrableOn (fun _ : ℝ=>C) (Icc (-2:ℝ) 2) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  calc
    _ ≤ ∫y in Icc (-2:ℝ) 2,C := setIntegral_mono_on hi hC measurableSet_Icc (by
      intro y hy
      exact (PrincipalContourMass.smallSlice_bound L hL F c E 0 hc hE hF hb' y).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (PrincipalContourMass.coefficient_mono L hL c E y 2 hE (abs_le.mpr hy)) (by norm_num)) oneMass_nonneg) threeMass_nonneg))
    _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num),smul_eq_mul];dsimp [C];ring

/-- A coarse bound valid for every scalar width at radius one. It is used only when
U is bounded, so its entire polynomial loss will enter a fixed constant. -/
theorem exists_bound (c : ℝ) (hc : 0<c) : ∃C : ℝ,0<C ∧
    ∀(L : Fin 4→ℝ),(∀i,0<L i) → ∀(F : Amplitude) (E Y : ℝ),0≤E → 0≤Y →
    (∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2)) →
    (∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^14*‖F (verticalLine ρ t) y‖≤E) →
    (∫y in Icc (-Y) Y,mass L F c 1 (horizontal L c 1 E 0) (horizontal L c 1 E 0) y)≤
      C*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*E*(1+Y)^9 := by
  let G := (2+(|1-c|+|1+c|))^8
  let a := 8*G*(4*c+2*oneMass/c^4)*threeMass
  let b := 8*G*3^8*oneMass*threeMass/c^4
  have ha : 0≤a := by have h1 := oneMass_nonneg;have h3 := threeMass_nonneg;dsimp [a,G];positivity
  have hb0 : 0≤b := by have h1 := oneMass_nonneg;have h3 := threeMass_nonneg;dsimp [b,G];positivity
  refine ⟨1+a+b,by positivity,?_⟩
  intro L hL F E Y hE hY hF hb
  have hs := (CompactMellinScaleEnvelope.scale_pos L hL (1-c) (1+c)).le
  have hm := (PrincipalContourMass.integral_bound L hL F c 1 E Y 0 hc (by norm_num) hE hY hF hb).2
  simp only [mul_one] at hm
  have hsmall := div_le_div_of_nonneg_right (small_bound L hL F c E hc.le hE hF hb) (show 0≤c^4 by positivity)
  have hy9 : Y*(1+Y)^8≤(1+Y)^9 := by
    calc
      _ ≤ (1+Y)*(1+Y)^8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have hy1 : 1≤(1+Y)^9 := one_le_pow₀ (by linarith)
  have he : 8*Y*PrincipalContourEdges.coefficient L c 1 E 0 Y*threeMass+
      (8*CoordinatePrincipalRadial.coefficient L (1-c) (1+c) 2 E*oneMass*threeMass)/c^4=
      (CompactMellinScaleEnvelope.scale L (1-c) (1+c)*E)*(a*(Y*(1+Y)^8)+b) := by
    unfold PrincipalContourEdges.coefficient CoordinatePrincipalRadial.coefficient
    rw [abs_of_nonneg hY]
    dsimp [a,b,G]
    simp only [show |(2:ℝ)|=2 by norm_num,one_pow,show (1+2:ℝ)=3 by norm_num,div_eq_mul_inv,inv_one,mul_one,mul_add,add_mul]
    ac_rfl
  calc
    _ ≤ 8*Y*PrincipalContourEdges.coefficient L c 1 E 0 Y*threeMass+
        (8*CoordinatePrincipalRadial.coefficient L (1-c) (1+c) 2 E*oneMass*threeMass)/c^4 := hm.trans (add_le_add le_rfl hsmall)
    _ = (CompactMellinScaleEnvelope.scale L (1-c) (1+c)*E)*(a*(Y*(1+Y)^8)+b) := he
    _ ≤ (CompactMellinScaleEnvelope.scale L (1-c) (1+c)*E)*((1+a+b)*(1+Y)^9) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hs hE)
      have h1 := mul_le_mul_of_nonneg_left hy9 ha
      have h2 := mul_le_mul_of_nonneg_left hy1 hb0
      calc
        _ ≤ a*(1+Y)^9+b*(1+Y)^9 := add_le_add h1 (by simpa using h2)
        _ = (a+b)*(1+Y)^9 := (add_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.PrincipalContourCoarseMass
