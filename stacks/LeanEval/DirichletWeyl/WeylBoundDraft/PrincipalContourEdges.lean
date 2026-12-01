module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourRadial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.PrincipalContourEdges
open ProductMellin AnisotropicHMellin AnisotropicPrincipalCoordinate
open AnisotropicPrincipalErrorWeight AnisotropicPrincipalErrorIntegral PrincipalContourRadial

/-- Explicit large-y scalar edge coefficient. The horizontal and both exterior
vertical contributions retain the same arbitrary inverse-radius saving. -/
def coefficient (L : Fin 4→ℝ) (c R B : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  CoordinatePrincipalRadial.coefficient L (1-c) (1+c) y B/R^N*(4*c+2*oneMass/c^4)

lemma coefficient_nonneg (L : Fin 4→ℝ) (hL : ∀i,0<L i) (c R B : ℝ) (N : ℕ)
    (hc : 0≤c) (hR : 0≤R) (hB : 0≤B) (y : ℝ) : 0≤coefficient L c R B N y := by
  have h := CoordinatePrincipalRadial.coefficient_nonneg L hL (1-c) (1+c) y B hB
  have h1 := oneMass_nonneg
  unfold coefficient
  positivity

lemma bound (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c R B : ℝ) (N : ℕ) (hc : 0<c) (hR : 1≤R) (hB : 0≤B)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B)
    (y : ℝ) (hy : 2*R < |y|) (j : Fin 4) (u : Fin 3→ℝ) :
    edgeWeight L F c R (horizontal L c R B N) (horizontal L c R B N) y j u≤
      coefficient L c R B N y/(1+‖u‖)^4 := by
  have hRp : 0<R := by linarith
  let σ := AnisotropicPrincipalProduct.line (1-c) (1+c) j.val
  let H := horizontal L c R B N j y u
  have hH : 0≤H := horizontal_nonneg L hL c R B N (by linarith) hB j y u
  have ha : 1-c∈Icc (1-c) (1+c) := ⟨le_rfl,by linarith⟩
  have hb' : 1+c∈Icc (1-c) (1+c) := ⟨by linarith,le_rfl⟩
  have hv (a : ℝ) (ha : a∈Icc (1-c) (1+c)) (S : Set ℝ) (hS : MeasurableSet S)
      (hrad : ∀r∈S,R≤1+‖CoordinateIntegral.insert j r u‖) :
      (∫r in S,AnisotropicCoordinateEnvelope.verticalWeight L F σ j u a y r)≤H*oneMass :=
    (vertical L hL F c R B N hRp hB σ (mixed_mem hc.le j.val) hF hb j u a y ha S hS hrad).2
  by_cases hu : good u R
  · have hrad (r : ℝ) (hr : r∈(Icc (-R) R)ᶜ) : R≤1+‖CoordinateIntegral.insert j r u‖ := by
      have hrr : R < |r| := lt_of_not_ge (fun h=>hr (abs_le.mp h))
      have hn := CoordinateRadialEnvelope.abs_le_norm j r u
      linarith
    have hm := hv (1-c) ha _ measurableSet_Icc.compl hrad
    have hp := hv (1+c) hb' _ measurableSet_Icc.compl hrad
    have hhor : (H+H)*(2*c)/(|y|-R)^4≤4*c*H := by
      have hh : (H+H)*(2*c)/(|y|-R)^4≤(H+H)*(2*c) :=
        div_le_self (by positivity) (one_le_pow₀ (by linarith))
      exact hh.trans_eq (by ring)
    simp only [edgeWeight,majorant,hu,ite_true]
    calc
      _ ≤ 4*c*H+(H*oneMass+H*oneMass)/c^4 := add_le_add hhor
        (div_le_div_of_nonneg_right (add_le_add hp hm) (by positivity))
      _ = _ := by dsimp [H,horizontal,coefficient];ring
  · have hnorm : R < ‖u‖ := by
      by_contra hn
      apply hu
      intro i
      exact (show |u i|≤‖u‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i).trans (le_of_not_gt hn)
    have hrad (r : ℝ) (_hr : r∈(univ:Set ℝ)) : R≤1+‖CoordinateIntegral.insert j r u‖ := by
      have hn := CoordinateRadialEnvelope.norm_le_norm j r u
      linarith
    have hm := hv (1-c) ha univ MeasurableSet.univ hrad
    have hp := hv (1+c) hb' univ MeasurableSet.univ hrad
    simp only [Measure.restrict_univ] at hm hp
    simp only [edgeWeight,majorant,hu,ite_false]
    calc
      _ ≤ (H*oneMass+H*oneMass)/c^4 := div_le_div_of_nonneg_right (add_le_add hp hm) (by positivity)
      _ ≤ 4*c*H+(H*oneMass+H*oneMass)/c^4 := le_add_of_nonneg_left (by positivity)
      _ = _ := by dsimp [H,horizontal,coefficient];ring

lemma integrable_bound (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c R B : ℝ) (N : ℕ) (hc : 0<c) (hR : 1≤R) (hB : 0≤B)
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B)
    (y : ℝ) (hy : 2*R < |y|) (j : Fin 4) :
    Integrable (edgeWeight L F c R (horizontal L c R B N) (horizontal L c R B N) y j) ∧
    (∫u : Fin 3→ℝ,edgeWeight L F c R (horizontal L c R B N) (horizontal L c R B N) y j u)≤
      coefficient L c R B N y*threeMass := by
  let W := edgeWeight L F c R (horizontal L c R B N) (horizontal L c R B N) y j
  have hm := (PrincipalErrorMeasurability.edge L F c R _ _ hF (horizontal_measurable L c R B N)
    (horizontal_measurable L c R B N) j).comp_measurable ((measurable_const (a:=y)).prodMk measurable_id)
  have hn (u : Fin 3→ℝ) : 0≤W u := majorant_nonneg L hL F _ j u c R y _ _ hc.le
    (horizontal_nonneg L hL c R B N (by linarith) hB j y u)
    (horizontal_nonneg L hL c R B N (by linarith) hB j y u)
  have hp (u : Fin 3→ℝ) : W u≤coefficient L c R B N y*(1/(1+‖u‖)^4) :=
    (bound L hL F c R B N hc hR hB hF hb y hy j u).trans_eq (by ring)
  have hi := ((CoordinateRadialEnvelope.integrable_envelope 3).const_mul (coefficient L c R B N y)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun u=>by
      change ‖W u‖≤_
      rw [Real.norm_of_nonneg (hn u)]
      exact hp u))
  refine ⟨hi,?_⟩
  exact (integral_mono hi ((CoordinateRadialEnvelope.integrable_envelope 3).const_mul _) hp).trans_eq (integral_const_mul _ _)

end DirichletWeylBound.PrincipalContourEdges
