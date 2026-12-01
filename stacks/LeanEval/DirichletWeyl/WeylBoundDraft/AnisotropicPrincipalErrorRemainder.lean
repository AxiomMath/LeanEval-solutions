module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalErrorIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalErrorRemainder
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin
open AnisotropicPrincipalCoordinate AnisotropicPrincipalProduct AnisotropicPrincipalErrorWeight
open AnisotropicPrincipalErrorIntegral

/-- Explicit F-only hypotheses at one y. None is an estimate on a principal term or residual. -/
structure Envelope (L : Fin 4 → ℝ) (F : Amplitude) (c R : ℝ)
    (Hm Hp : Fin 4 → ℝ → (Fin 3 → ℝ) → ℝ) (y : ℝ) : Prop where
  minus_nonneg : ∀j u,0≤Hm j y u
  plus_nonneg : ∀j u,0≤Hp j y u
  vertical_integrable : 2*R < |y| → ∀j : Fin 4,∀u : Fin 3 → ℝ,
    Integrable (AnisotropicCoordinateEnvelope.verticalWeight L F (line (1-c) (1+c) j.val) j u (1-c) y) ∧
    Integrable (AnisotropicCoordinateEnvelope.verticalWeight L F (line (1-c) (1+c) j.val) j u (1+c) y)
  horizontal : 2*R < |y| → ∀j : Fin 4,∀u,good u R → ∀x∈Icc (1-c) (1+c),
    boundaryWeight L F (line (1-c) (1+c) j.val) j u (-R) x y≤Hm j y u ∧
    boundaryWeight L F (line (1-c) (1+c) j.val) j u R x y≤Hp j y u
  edge_integrable : 2*R < |y| → ∀j : Fin 4,Integrable (edgeWeight L F c R Hm Hp y j)
  small_integrable : |y|≤2*R →
    Integrable (fun t : Space=>AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1+c) t) y) ∧
    Integrable (fun t : Space=>AnisotropicPrincipalEnvelope.weight L F (verticalLine (fun _=>1-c) t) y)

/-- Exact five-variable normalization for the quantitative error estimate. The entire y integral,
including small-y concentration, remains visible and the full gain 1/V is retained. -/
theorem exists_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀(F : Amplitude) (R V U : ℝ),0≤R → 0<V →
      ∀Hm Hp : Fin 4 → ℝ → (Fin 3 → ℝ) → ℝ,
      (∀y∈Icc (-U) U,|y|≤2*R → R < |y| → ∀s : Fin 4 → ℂ,
        (∀i,s i∈AnisotropicContourRectangle.rectangle (1-c) (1+c) R) → ∀j,
        DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j)) →
      (∀y∈Icc (-U) U,|y|≤2*R → R < |y| → ∀k : ℕ,k≤4 →
        Integrable (integrand χ L F y (line (1-c) (1+c) k))) →
      (∀y∈Icc (-U) U,Envelope L F c R Hm Hp y) →
      IntegrableOn (mass L F c R Hm Hp) (Icc (-U) U) →
      ‖AnisotropicPrincipalShift.remainder χ L F (1-c) (1+c) R V U‖≤
        C*(q:ℝ)^(c+ε)/(V*(2*π)^4)*(∫y in Icc (-U) U,mass L F c R Hm Hp y) := by
  obtain ⟨C,hC,hb⟩ := exists_contour_bound c ε hc hc2 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F R V U hR hV Hm Hp hF hi henv hmi
  have hn : ‖∫y in Icc (-U) U,AnisotropicPrincipalShift.contourError χ L F (1-c) (1+c) R y‖≤
      C*(q:ℝ)^(c+ε)*(∫y in Icc (-U) U,mass L F c R Hm Hp y) := by
    calc
      _ ≤ ∫y in Icc (-U) U,C*(q:ℝ)^(c+ε)*mass L F c R Hm Hp y :=
        norm_integral_le_of_norm_le (hmi.const_mul _) (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          have he := henv y hy
          exact hb q hq χ hχ L hL F R y hR Hm Hp he.minus_nonneg he.plus_nonneg
            he.vertical_integrable he.horizontal he.edge_integrable he.small_integrable
            (fun hnear=>contourError_eq_difference hq χ hχ L F hc hc2 hR y
              (hF y hy hnear) (hi y hy hnear)))
      _ = _ := integral_const_mul _ _
  calc
    _ = V⁻¹*((2*π)^4)⁻¹*‖∫y in Icc (-U) U,AnisotropicPrincipalShift.contourError χ L F (1-c) (1+c) R y‖ := by
      simp only [AnisotropicPrincipalShift.remainder,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hV,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    _ ≤ V⁻¹*((2*π)^4)⁻¹*(C*(q:ℝ)^(c+ε)*(∫y in Icc (-U) U,mass L F c R Hm Hp y)) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

/-- Amplitude-mass scalar bounds are applied only after restoring the original normalization. -/
theorem exists_mass_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀(F : Amplitude) (R V U : ℝ),0≤R → 0<V →
      ∀Hm Hp : Fin 4 → ℝ → (Fin 3 → ℝ) → ℝ,
      (∀y∈Icc (-U) U,|y|≤2*R → R < |y| → ∀s : Fin 4 → ℂ,
        (∀i,s i∈AnisotropicContourRectangle.rectangle (1-c) (1+c) R) → ∀j,
        DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j)) →
      (∀y∈Icc (-U) U,|y|≤2*R → R < |y| → ∀k : ℕ,k≤4 →
        Integrable (integrand χ L F y (line (1-c) (1+c) k))) →
      (∀y∈Icc (-U) U,Envelope L F c R Hm Hp y) →
      IntegrableOn (mass L F c R Hm Hp) (Icc (-U) U) → ∀B : ℝ,
      (∫y in Icc (-U) U,mass L F c R Hm Hp y)≤B →
      ‖AnisotropicPrincipalShift.remainder χ L F (1-c) (1+c) R V U‖≤C*(q:ℝ)^(c+ε)*B/V := by
  obtain ⟨C,hC,hb⟩ := exists_bound c ε hc hc2 hε
  refine ⟨C/(2*π)^4,by positivity,?_⟩
  intro q _ hq χ hχ L hL F R V U hR hV Hm Hp hF hi henv hmi B hB
  exact (hb q hq χ hχ L hL F R V U hR hV Hm Hp hF hi henv hmi).trans
    ((mul_le_mul_of_nonneg_left hB (by positivity : 0≤C*(q:ℝ)^(c+ε)/(V*(2*π)^4))).trans_eq (by ring))

end DirichletWeylBound.AnisotropicPrincipalErrorRemainder
