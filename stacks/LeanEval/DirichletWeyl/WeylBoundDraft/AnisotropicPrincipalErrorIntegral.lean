module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalErrorWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalErrorIntegral
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin
open AnisotropicPrincipalCoordinate AnisotropicPrincipalProduct AnisotropicPrincipalErrorWeight
attribute [local instance] Classical.propDecidable

lemma line_mixed (c : ℝ) (k : ℕ) (i : Fin 4) :
    line (1-c) (1+c) k i=1-c ∨ line (1-c) (1+c) k i=1+c := by
  unfold line
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

def edgeWeight (L : Fin 4 → ℝ) (F : Amplitude) (c R : ℝ)
    (Hm Hp : Fin 4 → ℝ → (Fin 3 → ℝ) → ℝ) (y : ℝ) (j : Fin 4) (u : Fin 3 → ℝ) : ℝ :=
  majorant L F (line (1-c) (1+c) j.val) j u c R y (Hm j y u) (Hp j y u)

/-- Small-y concentration is measured on the two actual endpoint lines. -/
def smallWeight (L : Fin 4 → ℝ) (F : Amplitude) (c y : ℝ) (t : Space) : ℝ :=
  AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1+c) t) y+
    AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1-c) t) y

/-- The error mass separates large-y transverse tails/edges from small-y concentration.
There is no derivative in y and the y measure has not been absorbed into a radial norm. -/
def mass (L : Fin 4 → ℝ) (F : Amplitude) (c R : ℝ)
    (Hm Hp : Fin 4 → ℝ → (Fin 3 → ℝ) → ℝ) (y : ℝ) : ℝ :=
  if 2*R < |y| then ∑j : Fin 4,∫u : Fin 3 → ℝ,edgeWeight L F c R Hm Hp y j u
  else (∫t : Space,smallWeight L F c y t)/c^4

/-- The exact retained error equals the full endpoint difference whenever the actual finite
contour shift is justified. This permits a buffer around the pole-separation threshold. -/
lemma contourError_eq_difference {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (L : Fin 4 → ℝ) (F : Amplitude)
    {c R : ℝ} (hc : 0<c) (hc2 : c<1/2) (hR : 0≤R) (y : ℝ)
    (hF : R < |y| → ∀s : Fin 4 → ℂ,
      (∀i,s i∈AnisotropicContourRectangle.rectangle (1-c) (1+c) R) → ∀j,
      DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j))
    (hi : R < |y| → ∀k : ℕ,k≤4 → Integrable (integrand χ L F y (line (1-c) (1+c) k))) :
    AnisotropicPrincipalShift.contourError χ L F (1-c) (1+c) R y=
      (∫t : Space,integrand χ L F y (fun _=>1+c) t)-
      (∫t : Space,integrand χ L F y (fun _=>1-c) t) := by
  by_cases hy : R < |y|
  · have he := (AnisotropicPrincipalProduct.integral_shift hq χ hχ L F y
      (by linarith) (by linarith) hR hy (hF hy) (hi hy)).2
    simp only [AnisotropicPrincipalShift.contourError,hy,ite_true]
    rw [he]
    ring
  · simp only [AnisotropicPrincipalShift.contourError,hy,ite_false]

/-- Four-coordinate error bound at each y from genuine F envelopes. The finite horizontal
values and both kinds of transverse tails are the literal expressions in edgeWeight. -/
theorem exists_contour_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀(F : Amplitude) (R y : ℝ),0≤R → ∀Hm Hp : Fin 4 → ℝ → (Fin 3 → ℝ) → ℝ,
      (∀j u,0≤Hm j y u) → (∀j u,0≤Hp j y u) →
      (2*R < |y| → ∀j : Fin 4,∀u : Fin 3 → ℝ,
        Integrable (AnisotropicCoordinateEnvelope.verticalWeight L F (line (1-c) (1+c) j.val) j u (1-c) y) ∧
        Integrable (AnisotropicCoordinateEnvelope.verticalWeight L F (line (1-c) (1+c) j.val) j u (1+c) y)) →
      (2*R < |y| → ∀j : Fin 4,∀u,good u R → ∀x∈Icc (1-c) (1+c),
        boundaryWeight L F (line (1-c) (1+c) j.val) j u (-R) x y≤Hm j y u ∧
        boundaryWeight L F (line (1-c) (1+c) j.val) j u R x y≤Hp j y u) →
      (2*R < |y| → ∀j : Fin 4,Integrable (edgeWeight L F c R Hm Hp y j)) →
      (|y|≤2*R → Integrable (fun t : Space=>AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1+c) t) y) ∧
        Integrable (fun t : Space=>AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1-c) t) y)) →
      (|y|≤2*R → AnisotropicPrincipalShift.contourError χ L F (1-c) (1+c) R y=
        (∫t : Space,integrand χ L F y (fun _=>1+c) t)-
        (∫t : Space,integrand χ L F y (fun _=>1-c) t)) →
      ‖AnisotropicPrincipalShift.contourError χ L F (1-c) (1+c) R y‖≤
        C*(q:ℝ)^(c+ε)*mass L F c R Hm Hp y := by
  obtain ⟨Ce,hCe,he⟩ := exists_error_bound c ε hc hc2 hε
  obtain ⟨Cv,hCv,hv⟩ := AnisotropicPrincipalEnvelope.exists_integrand_bound c ε hc hc2 hε
  let C := Ce+Cv
  have hC : 0<C := by dsimp [C];linarith
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F R y hR Hm Hp hHm hHp hi hh hmi hsi hshift
  let K := C*(q:ℝ)^(c+ε)
  have hK : 0≤K := by dsimp [K];positivity
  have heC : Ce≤C := by dsimp [C];linarith
  have hvC : Cv≤C := by dsimp [C];linarith
  by_cases hy : 2*R < |y|
  · have hyR : R < |y| := by linarith
    have hj (j : Fin 4) :
        ‖∫u : Fin 3 → ℝ,error χ L F y (line (1-c) (1+c) j.val) j (1-c) (1+c) R u‖≤
          K*∫u : Fin 3 → ℝ,edgeWeight L F c R Hm Hp y j u := by
      calc
        _ ≤ ∫u : Fin 3 → ℝ,K*edgeWeight L F c R Hm Hp y j u :=
          norm_integral_le_of_norm_le ((hmi hy j).const_mul K) (by
            filter_upwards [] with u
            have hb := he q hq χ hχ L hL F _ (line_mixed c j.val) j u R y hR hyR
              (hi hy j u).1 (hi hy j u).2 (Hm j y u) (Hp j y u)
              (fun hu x hx=>(hh hy j u hu x hx).1) (fun hu x hx=>(hh hy j u hu x hx).2)
            exact hb.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right heC (by positivity))
              (majorant_nonneg L hL F _ j u c R y _ _ hc.le (hHm j u) (hHp j u))))
        _ = _ := integral_const_mul _ _
    simp only [AnisotropicPrincipalShift.contourError,mass,hy,hyR,ite_true]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _=>hj j)).trans_eq (Finset.mul_sum ..).symm)
  · have hyle : |y|≤2*R := le_of_not_gt hy
    obtain ⟨hip,him⟩ := hsi hyle
    have hplus : ‖∫t : Space,integrand χ L F y (fun _=>1+c) t‖≤
        Cv*(q:ℝ)^(c+ε)/c^4*∫t : Space,AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1+c) t) y := by
      calc
        _ ≤ ∫t : Space,Cv*(q:ℝ)^(c+ε)/c^4*AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1+c) t) y :=
          norm_integral_le_of_norm_le (hip.const_mul _) (Filter.Eventually.of_forall
            (fun t=>hv q hq χ hχ L hL F (fun _=>1+c) (fun _=>Or.inr rfl) t y))
        _ = _ := integral_const_mul _ _
    have hminus : ‖∫t : Space,integrand χ L F y (fun _=>1-c) t‖≤
        Cv*(q:ℝ)^(c+ε)/c^4*∫t : Space,AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1-c) t) y := by
      calc
        _ ≤ ∫t : Space,Cv*(q:ℝ)^(c+ε)/c^4*AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1-c) t) y :=
          norm_integral_le_of_norm_le (him.const_mul _) (Filter.Eventually.of_forall
            (fun t=>hv q hq χ hχ L hL F (fun _=>1-c) (fun _=>Or.inl rfl) t y))
        _ = _ := integral_const_mul _ _
    have hn : 0≤∫t : Space,smallWeight L F c y t := integral_nonneg (fun t=>add_nonneg
      (AnisotropicPrincipalEnvelope.weight_nonneg L hL F _ _) (AnisotropicPrincipalEnvelope.weight_nonneg L hL F _ _))
    rw [hshift hyle]
    simp only [mass,hy,ite_false]
    calc
      _ ≤ ‖∫t : Space,integrand χ L F y (fun _=>1+c) t‖+‖∫t : Space,integrand χ L F y (fun _=>1-c) t‖ := norm_sub_le _ _
      _ ≤ Cv*(q:ℝ)^(c+ε)/c^4*(∫t : Space,smallWeight L F c y t) :=
        (add_le_add hplus hminus).trans_eq (by simp only [smallWeight,integral_add hip him];ring)
      _ ≤ _ := by
        have h : Cv*(q:ℝ)^(c+ε)/c^4*(∫t : Space,smallWeight L F c y t)≤
            C*(q:ℝ)^(c+ε)/c^4*(∫t : Space,smallWeight L F c y t) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvC (by positivity)) (by positivity)) hn
        exact h.trans_eq (by ring)

end DirichletWeylBound.AnisotropicPrincipalErrorIntegral
