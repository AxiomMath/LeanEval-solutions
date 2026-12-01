module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalErrorMeasurability

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.PrincipalContourRadial
open ProductMellin AnisotropicHMellin AnisotropicPrincipalCoordinate
open AnisotropicPrincipalErrorWeight AnisotropicPrincipalErrorIntegral

/-- The scalar coordinate mass and the genuine remaining-coordinate Lebesgue mass. -/
def oneMass : ℝ := ∫r : ℝ,1/(1+|r|)^2
def threeMass : ℝ := ∫u : Fin 3→ℝ,1/(1+‖u‖)^4

def horizontal (L : Fin 4→ℝ) (c R B : ℝ) (N : ℕ) (_j : Fin 4) (y : ℝ) (u : Fin 3→ℝ) : ℝ :=
  CoordinatePrincipalRadial.coefficient L (1-c) (1+c) y B/R^N/(1+‖u‖)^4

lemma oneMass_nonneg : 0≤oneMass := integral_nonneg (fun _=>by positivity)
lemma threeMass_nonneg : 0≤threeMass := integral_nonneg (fun _=>by positivity)

lemma horizontal_nonneg (L : Fin 4→ℝ) (hL : ∀i,0<L i) (c R B : ℝ) (N : ℕ)
    (hR : 0≤R) (hB : 0≤B) (j : Fin 4) (y : ℝ) (u : Fin 3→ℝ) :
    0≤horizontal L c R B N j y u := by
  exact div_nonneg (div_nonneg (CoordinatePrincipalRadial.coefficient_nonneg L hL _ _ _ _ hB) (by positivity)) (by positivity)

lemma horizontal_measurable (L : Fin 4→ℝ) (c R B : ℝ) (N : ℕ) (j : Fin 4) :
    StronglyMeasurable (fun p : ℝ×(Fin 3→ℝ)=>horizontal L c R B N j p.1 p.2) := by
  unfold horizontal CoordinatePrincipalRadial.coefficient
  have hn : Continuous (fun p : ℝ×(Fin 3→ℝ)=>
      CompactMellinScaleEnvelope.scale L (1-c) (1+c)*(2+(|1-c|+|1+c|))^8*(1+|p.1|)^8*B) := by fun_prop
  exact ((hn.div_const (R^N)).div (by fun_prop) (fun p=>by positivity)).stronglyMeasurable

lemma mixed_mem {c : ℝ} (hc : 0≤c) (k : ℕ) (i : Fin 4) :
    AnisotropicPrincipalProduct.line (1-c) (1+c) k i∈Icc (1-c) (1+c) := by
  rcases line_mixed c k i with h|h <;> rw [h] <;> constructor <;> linarith

lemma update_mem {c : ℝ} (σ : Fin 4→ℝ) (hσ : ∀i,σ i∈Icc (1-c) (1+c))
    (j : Fin 4) (a : ℝ) (ha : a∈Icc (1-c) (1+c)) :
    ∀i,Function.update σ j a i∈Icc (1-c) (1+c) := by
  intro i
  by_cases hij : i=j
  · subst i;simpa using ha
  · simpa only [Function.update_of_ne hij] using hσ i

lemma boundary (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c R B : ℝ) (N : ℕ) (hR : 0<R) (σ : Fin 4→ℝ)
    (hσ : ∀i,σ i∈Icc (1-c) (1+c))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B)
    (j : Fin 4) (u : Fin 3→ℝ) (r x y : ℝ) (hr : R≤|r|) (hx : x∈Icc (1-c) (1+c)) :
    boundaryWeight L F σ j u r x y≤horizontal L c R B N j y u := by
  rw [boundaryWeight,←line_insert]
  have hrad : R≤1+‖CoordinateIntegral.insert j r u‖ :=
    (hr.trans (CoordinateRadialEnvelope.abs_le_norm j r u)).trans (by linarith [norm_nonneg (CoordinateIntegral.insert j r u)])
  have h := CoordinatePrincipalRadial.point_bound L hL F (1-c) (1+c) (Function.update σ j x)
    (update_mem σ hσ j x hx) j u r R y B N hR hrad (hb _ (update_mem σ hσ j x hx) _ y)
  have hcoeff : 0≤CoordinatePrincipalRadial.coefficient L (1-c) (1+c) y B := by
    have hB : 0≤B := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hb _ (update_mem σ hσ j x hx) (CoordinateIntegral.insert j r u) y)
    exact CoordinatePrincipalRadial.coefficient_nonneg L hL _ _ _ _ hB
  exact h.trans (by
    unfold horizontal
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact div_le_self (div_nonneg hcoeff (pow_nonneg hR.le _)) (one_le_pow₀ (by linarith [abs_nonneg r])))

lemma vertical (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c R B : ℝ) (N : ℕ) (hR : 0<R) (hB : 0≤B) (σ : Fin 4→ℝ)
    (hσ : ∀i,σ i∈Icc (1-c) (1+c))
    (hF : ∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hb : ∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B)
    (j : Fin 4) (u : Fin 3→ℝ) (a y : ℝ) (ha : a∈Icc (1-c) (1+c))
    (S : Set ℝ) (hS : MeasurableSet S)
    (hrad : ∀r∈S,R≤1+‖CoordinateIntegral.insert j r u‖) :
    IntegrableOn (AnisotropicCoordinateEnvelope.verticalWeight L F σ j u a y) S ∧
    (∫r in S,AnisotropicCoordinateEnvelope.verticalWeight L F σ j u a y r)≤
      horizontal L c R B N j y u*oneMass := by
  exact CoordinatePrincipalRadial.vertical_mass L hL F (1-c) (1+c) (Function.update σ j a)
    (update_mem σ hσ j a ha) j u R y B N hR hB
    ((hF _).comp (continuous_id.prodMk continuous_const))
    (fun t=>hb _ (update_mem σ hσ j a ha) t y) S hS hrad

lemma full_weight (L : Fin 4→ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (c B : ℝ) (N : ℕ) (hB : 0≤B) (ρ : Fin 4→ℝ)
    (hρ : ∀i,ρ i∈Icc (1-c) (1+c))
    (hF : Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2))
    (hb : ∀t : Space,∀y : ℝ,(1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B) (y : ℝ) :
    Integrable (fun t : Space=>AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ t) y) ∧
    (∫t : Space,AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ t) y)≤
      CoordinatePrincipalRadial.coefficient L (1-c) (1+c) y B*oneMass*threeMass := by
  have hb14 := PrincipalWeightRegularity.lower_radial (by omega : 14≤14+N) (fun t=>hb t y)
  have hi := PrincipalWeightRegularity.integrable_weight L hL F ρ y B hB
    (hF.comp (continuous_id.prodMk continuous_const))
    (PrincipalWeightRegularity.lower_radial (by omega : 13≤14+N) (fun t=>hb t y))
  have hic := (CoordinateIntegral.measurePreserving_coordinateEquiv (0:Fin 4)).integrable_comp_of_integrable hi
  have hv (u : Fin 3→ℝ) := CoordinatePrincipalRadial.vertical_mass L hL F (1-c) (1+c) ρ hρ
    (0:Fin 4) u 1 y B 0 (by norm_num) hB (hF.comp (continuous_id.prodMk continuous_const))
    (by simpa using hb14) univ MeasurableSet.univ (by intro r _;linarith [norm_nonneg (CoordinateIntegral.insert (0:Fin 4) r u)])
  have he (u : Fin 3→ℝ) :
      (∫r : ℝ,AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ (CoordinateIntegral.insert (0:Fin 4) r u)) y)≤
      (CoordinatePrincipalRadial.coefficient L (1-c) (1+c) y B*oneMass)*(1/(1+‖u‖)^4) := by
    have h := (hv u).2
    simp only [one_pow,div_one,Measure.restrict_univ] at h
    calc
      _ ≤ CoordinatePrincipalRadial.coefficient L (1-c) (1+c) y B/(1+‖u‖)^4*oneMass := h
      _ = _ := by ring
  refine ⟨hi,?_⟩
  calc
    _ = ∫u : Fin 3→ℝ,∫r : ℝ,AnisotropicPrincipalEnvelope.weight L F
        (verticalLine ρ (CoordinateIntegral.insert (0:Fin 4) r u)) y := by
      rw [←(CoordinateIntegral.measurePreserving_coordinateEquiv (0:Fin 4)).integral_comp']
      exact integral_prod_symm _ hic
    _ ≤ ∫u : Fin 3→ℝ,(CoordinatePrincipalRadial.coefficient L (1-c) (1+c) y B*oneMass)*(1/(1+‖u‖)^4) :=
      integral_mono hic.integral_prod_right ((CoordinateRadialEnvelope.integrable_envelope 3).const_mul _) he
    _ = _ := integral_const_mul _ _

end DirichletWeylBound.PrincipalContourRadial
