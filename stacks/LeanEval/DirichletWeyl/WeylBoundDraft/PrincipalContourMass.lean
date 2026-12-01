module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourEdges

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.PrincipalContourMass
open ProductMellin AnisotropicHMellin AnisotropicPrincipalCoordinate
open AnisotropicPrincipalErrorWeight AnisotropicPrincipalErrorIntegral PrincipalContourRadial

/-- Both actual endpoint weights, with their full small-y concentration retained. -/
def smallSlice (L : Fin 4→ℝ) (F : Amplitude) (c y : ℝ) : ℝ :=
  ∫t : Space,smallWeight L F c y t

lemma smallSlice_nonneg (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude) (c y : ℝ) :
    0≤smallSlice L F c y := integral_nonneg (fun _=>add_nonneg
      (AnisotropicPrincipalEnvelope.weight_nonneg L hL F _ _) (AnisotropicPrincipalEnvelope.weight_nonneg L hL F _ _))

lemma smallSlice_measurable (L : Fin 4→ℝ) (F : Amplitude) (c : ℝ)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2)) :
    StronglyMeasurable (smallSlice L F c) :=
  ((PrincipalWeightRegularity.continuous_weight L F (fun _=>1+c) (hF _)).add
    (PrincipalWeightRegularity.continuous_weight L F (fun _=>1-c) (hF _))).stronglyMeasurable.integral_prod_left'

lemma smallSlice_bound (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c B : ℝ) (N : ℕ) (hc : 0≤c) (hB : 0≤B)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B) (y : ℝ) :
    smallSlice L F c y≤2*CoordinatePrincipalRadial.coefficient L (1-c) (1+c) y B*oneMass*threeMass := by
  have hm : ∀i : Fin 4,(1-c)∈Icc (1-c) (1+c) := fun _=>⟨le_rfl,by linarith⟩
  have hp : ∀i : Fin 4,(1+c)∈Icc (1-c) (1+c) := fun _=>⟨by linarith,le_rfl⟩
  obtain ⟨him,hbm⟩ := full_weight L hL F c B N hB (fun _=>1-c) hm (hF _) (hb _ hm) y
  obtain ⟨hip,hbp⟩ := full_weight L hL F c B N hB (fun _=>1+c) hp (hF _) (hb _ hp) y
  unfold smallSlice smallWeight
  rw [integral_add hip him]
  exact (add_le_add hbp hbm).trans_eq (by ring)

lemma coefficient_mono (L : Fin 4→ℝ) (hL : ∀i,0<L i) (c B y Y : ℝ) (hB : 0≤B)
    (hy : |y|≤Y) : CoordinatePrincipalRadial.coefficient L (1-c) (1+c) y B≤
      CoordinatePrincipalRadial.coefficient L (1-c) (1+c) Y B := by
  have hs := (CompactMellinScaleEnvelope.scale_pos L hL (1-c) (1+c)).le
  unfold CoordinatePrincipalRadial.coefficient
  apply mul_le_mul_of_nonneg_right _ hB
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hs (by positivity))
  apply pow_le_pow_left₀ (by positivity)
  linarith [hy.trans (le_abs_self Y)]

lemma edgeCoefficient_mono (L : Fin 4→ℝ) (hL : ∀i,0<L i) (c R B y Y : ℝ) (N : ℕ)
    (hc : 0≤c) (hR : 0≤R) (hB : 0≤B) (hy : |y|≤Y) :
    PrincipalContourEdges.coefficient L c R B N y≤PrincipalContourEdges.coefficient L c R B N Y := by
  have hh := oneMass_nonneg
  unfold PrincipalContourEdges.coefficient
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (coefficient_mono L hL c B y Y hB hy) (by positivity)) (by positivity)

lemma smallSlice_integrable (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c B : ℝ) (N : ℕ) (hc : 0≤c) (hB : 0≤B)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B) (Y : ℝ) :
    IntegrableOn (smallSlice L F c) (Icc (-Y) Y) := by
  have hi : IntegrableOn (fun _ : ℝ=>2*CoordinatePrincipalRadial.coefficient L (1-c) (1+c) Y B*oneMass*threeMass) (Icc (-Y) Y) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply hi.mono' (smallSlice_measurable L F c hF).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Real.norm_of_nonneg (smallSlice_nonneg L hL F c y)]
  exact (smallSlice_bound L hL F c B N hc hB hF hb y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (coefficient_mono L hL c B y Y hB (abs_le.mpr hy)) (by norm_num)) oneMass_nonneg) threeMass_nonneg)

lemma mass_nonneg (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c R B : ℝ) (N : ℕ) (hc : 0≤c) (hR : 0≤R) (hB : 0≤B) (y : ℝ) :
    0≤mass L F c R (horizontal L c R B N) (horizontal L c R B N) y := by
  unfold mass
  split_ifs
  · exact Finset.sum_nonneg (fun j _=>integral_nonneg (fun u=>majorant_nonneg L hL F _ j u c R y _ _ hc
      (horizontal_nonneg L hL c R B N hR hB j y u) (horizontal_nonneg L hL c R B N hR hB j y u)))
  · exact div_nonneg (smallSlice_nonneg L hL F c y) (pow_nonneg hc _)

lemma point_bound (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c R B : ℝ) (N : ℕ) (hc : 0<c) (hR : 1≤R) (hB : 0≤B)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B) (y Y : ℝ) (hyY : |y|≤Y) :
    mass L F c R (horizontal L c R B N) (horizontal L c R B N) y≤
      4*PrincipalContourEdges.coefficient L c R B N Y*threeMass+
        (Icc (-(2*R)) (2*R)).indicator (fun z=>smallSlice L F c z/c^4) y := by
  classical
  have hE := PrincipalContourEdges.coefficient_nonneg L hL c R B N hc.le (by linarith) hB Y
  have h3 := threeMass_nonneg
  unfold mass
  by_cases hy : 2*R < |y|
  · simp only [hy,ite_true]
    have hm : y∉Icc (-(2*R)) (2*R) := fun h=>not_le_of_gt hy (abs_le.mpr h)
    rw [indicator_of_notMem hm,add_zero]
    calc
      _ ≤ ∑j : Fin 4,PrincipalContourEdges.coefficient L c R B N y*threeMass :=
        Finset.sum_le_sum (fun j _=>(PrincipalContourEdges.integrable_bound L hL F c R B N hc hR hB hF hb y hy j).2)
      _ = 4*PrincipalContourEdges.coefficient L c R B N y*threeMass := by simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (edgeCoefficient_mono L hL c R B y Y N hc.le (by linarith) hB hyY) (by norm_num)) h3
  · simp only [hy,ite_false]
    have hm : y∈Icc (-(2*R)) (2*R) := abs_le.mp (le_of_not_gt hy)
    rw [indicator_of_mem hm]
    exact le_add_of_nonneg_left (by positivity)

/-- The actual finite-y mass has only the displayed exterior term and the original
small-y double integral. No support cutoff or principal-pole cancellation is assumed. -/
theorem integral_bound (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c R B Y : ℝ) (N : ℕ) (hc : 0<c) (hR : 1≤R) (hB : 0≤B) (hY : 0≤Y)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B) :
    IntegrableOn (mass L F c R (horizontal L c R B N) (horizontal L c R B N)) (Icc (-Y) Y) ∧
    (∫y in Icc (-Y) Y,mass L F c R (horizontal L c R B N) (horizontal L c R B N) y)≤
      8*Y*PrincipalContourEdges.coefficient L c R B N Y*threeMass+
        (∫y in Icc (-(2*R)) (2*R),smallSlice L F c y)/c^4 := by
  classical
  let S := Icc (-(2*R)) (2*R)
  let E := 4*PrincipalContourEdges.coefficient L c R B N Y*threeMass
  let g : ℝ→ℝ := S.indicator (fun y=>smallSlice L F c y/c^4)
  have hiS := (smallSlice_integrable L hL F c B N hc.le hB hF hb (2*R)).div_const (c^4)
  have hig : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr hiS
  have hiE : IntegrableOn (fun _ : ℝ=>E) (Icc (-Y) Y) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hm := PrincipalErrorMeasurability.mass L F c R _ _ hF (horizontal_measurable L c R B N) (horizontal_measurable L c R B N)
  have hip := hiE.add hig.integrableOn
  have hi := hip.mono' hm.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_of_nonneg (mass_nonneg L hL F c R B N hc.le (by linarith) hB y)]
    exact point_bound L hL F c R B N hc hR hB hF hb y Y (abs_le.mpr hy))
  have hgn (y : ℝ) : 0≤g y := indicator_nonneg (fun z _=>div_nonneg (smallSlice_nonneg L hL F c z) (by positivity)) y
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫y in Icc (-Y) Y,E+g y := setIntegral_mono_on hi hip measurableSet_Icc (fun y hy=>point_bound L hL F c R B N hc hR hB hF hb y Y (abs_le.mpr hy))
    _ = 2*Y*E+∫y in Icc (-Y) Y,g y := by
      rw [integral_add hiE hig.integrableOn,setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
      ring
    _ ≤ 2*Y*E+∫y : ℝ,g y := add_le_add le_rfl (setIntegral_le_integral hig (Filter.Eventually.of_forall hgn))
    _ = _ := by rw [integral_indicator measurableSet_Icc,integral_div];dsimp [E];ring

end DirichletWeylBound.PrincipalContourMass
