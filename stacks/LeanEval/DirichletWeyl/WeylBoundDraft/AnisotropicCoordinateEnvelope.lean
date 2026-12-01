module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicCoordinateEnvelope
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin
attribute [local instance] Classical.propDecidable
open AnisotropicPrincipalCoordinate AnisotropicPrincipalRectangle AnisotropicContourTails VerticalContour

/-- Genuine vertical tail control from an integrable pointwise amplitude majorant. -/
lemma norm_tail_le (G : ℂ → ℂ) (a R K : ℝ) (w : ℝ → ℝ)
    (hw : IntegrableOn w (Icc (-R) R)ᶜ)
    (hb : ∀t∈(Icc (-R) R)ᶜ,‖G ((a:ℂ)+(t:ℂ)*I)‖≤K*w t) :
    ‖tail G a R‖≤K*∫t in (Icc (-R) R)ᶜ,w t := by
  calc
    _ ≤ ∫t in (Icc (-R) R)ᶜ,K*w t := norm_integral_le_of_norm_le (hw.const_mul K) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
      exact hb t ht)
    _ = _ := integral_const_mul _ _

lemma norm_vertical_le (G : ℂ → ℂ) (a K : ℝ) (w : ℝ → ℝ)
    (hw : Integrable w) (hb : ∀t : ℝ,‖G ((a:ℂ)+(t:ℂ)*I)‖≤K*w t) :
    ‖verticalIntegral G a‖≤K*∫t : ℝ,w t := by
  calc
    _ ≤ ∫t : ℝ,K*w t := norm_integral_le_of_norm_le (hw.const_mul K) (Filter.Eventually.of_forall hb)
    _ = _ := integral_const_mul _ _

/-- Both horizontal edges remain separate before taking norms; no analytic cancellation is used. -/
lemma norm_edges_le (G : ℂ → ℂ) (a b R Bminus Bplus : ℝ)
    (hm : ∀x∈uIcc a b,‖G ((x:ℂ)+(-R:ℝ)*I)‖≤Bminus)
    (hp : ∀x∈uIcc a b,‖G ((x:ℂ)+(R:ℂ)*I)‖≤Bplus) :
    ‖I*(horizontalIntegral G a b (-R)-horizontalIntegral G a b R)‖≤(Bminus+Bplus)*|b-a| := by
  rw [norm_mul,norm_I,one_mul]
  calc
    _ ≤ ‖horizontalIntegral G a b (-R)‖+‖horizontalIntegral G a b R‖ := norm_sub_le _ _
    _ ≤ Bminus*|b-a|+Bplus*|b-a| := add_le_add
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx=>hm x (uIoc_subset_uIcc hx)))
      (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx=>hp x (uIoc_subset_uIcc hx)))
    _ = _ := by ring

/-- The exact error is controlled by horizontal boundary envelopes and actual transverse
vertical tails inside the box, and by full vertical envelopes outside the box. -/
theorem norm_error_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (L : Fin 4 → ℝ)
    (F : Amplitude) (y : ℝ) (σ : Fin 4 → ℝ) (j : Fin 4) (a b R : ℝ) (u : Fin 3 → ℝ)
    (Ka Kb Bminus Bplus : ℝ) (wa wb : ℝ → ℝ) (hwa : Integrable wa) (hwb : Integrable wb)
    (ha : ∀t : ℝ,‖coordinate χ L F (fixed σ j u) j y ((a:ℂ)+(t:ℂ)*I)‖≤Ka*wa t)
    (hb : ∀t : ℝ,‖coordinate χ L F (fixed σ j u) j y ((b:ℂ)+(t:ℂ)*I)‖≤Kb*wb t)
    (hm : good u R → ∀x∈uIcc a b,‖coordinate χ L F (fixed σ j u) j y ((x:ℂ)+(-R:ℝ)*I)‖≤Bminus)
    (hp : good u R → ∀x∈uIcc a b,‖coordinate χ L F (fixed σ j u) j y ((x:ℂ)+(R:ℂ)*I)‖≤Bplus) :
    ‖error χ L F y σ j a b R u‖≤
      if good u R then (Bminus+Bplus)*|b-a|+
        Kb*(∫t in (Icc (-R) R)ᶜ,wb t)+Ka*(∫t in (Icc (-R) R)ᶜ,wa t)
      else Kb*(∫t : ℝ,wb t)+Ka*(∫t : ℝ,wa t) := by
  classical
  let G := coordinate χ L F (fixed σ j u) j y
  by_cases hu : good u R
  · simp only [error,hu,ite_true]
    calc
      _ ≤ ‖I*(horizontalIntegral G a b (-R)-horizontalIntegral G a b R)‖+‖tail G b R‖+‖tail G a R‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (norm_edges_le G a b R Bminus Bplus (hm hu) (hp hu))
        (norm_tail_le G b R Kb wb hwb.integrableOn (fun t _=>hb t)))
        (norm_tail_le G a R Ka wa hwa.integrableOn (fun t _=>ha t))
  · simp only [error,hu,ite_false]
    exact (norm_sub_le _ _).trans (add_le_add (norm_vertical_le G b Kb wb hwb hb)
      (norm_vertical_le G a Ka wa hwa ha))

/-- Actual weight of a one-coordinate vertical section. -/
def verticalWeight (L : Fin 4 → ℝ) (F : Amplitude) (σ : Fin 4 → ℝ)
    (j : Fin 4) (u : Fin 3 → ℝ) (a y t : ℝ) : ℝ :=
  AnisotropicPrincipalEnvelope.weight L F
    (verticalLine (Function.update σ j a) (CoordinateIntegral.insert j t u)) y

/-- The amplitude-only mixed-line theorem applies to the actual coordinate section without
any loss from the coordinate insertion map or a Fourier-convention change. -/
theorem exists_vertical_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀(F : Amplitude) (σ : Fin 4 → ℝ) (j : Fin 4) (u : Fin 3 → ℝ) (a : ℝ),
      (∀i,Function.update σ j a i=1-c ∨ Function.update σ j a i=1+c) → ∀y t : ℝ,
      ‖coordinate χ L F (fixed σ j u) j y ((a:ℂ)+(t:ℂ)*I)‖≤
        C*(q:ℝ)^(c+ε)/c^4*verticalWeight L F σ j u a y t := by
  obtain ⟨C,hC,hb⟩ := AnisotropicPrincipalEnvelope.exists_integrand_bound c ε hc hc2 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F σ j u a hs y t
  rw [←integrand_insert]
  exact hb q hq χ hχ L hL F _ hs _ y

end DirichletWeylBound.AnisotropicCoordinateEnvelope
