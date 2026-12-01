module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalErrorRemainder

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalErrorData
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin
open AnisotropicPrincipalCoordinate AnisotropicPrincipalProduct AnisotropicPrincipalErrorIntegral

/-- Concrete analytic hypotheses for the actual amplitude. The buffer uses exact contour
holomorphy/integrability; all quantitative hypotheses are stated solely on F weights. -/
structure Data {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (L : Fin 4 → ℝ)
    (F : Amplitude) (c R V U : ℝ) (Hm Hp : Fin 4 → ℝ → (Fin 3 → ℝ) → ℝ) : Prop where
  scale_pos : ∀i,0<L i
  radius_nonneg : 0≤R
  normalization_pos : 0<V
  holomorphic : ∀y∈Icc (-U) U,|y|≤2*R → R < |y| → ∀s : Fin 4 → ℂ,
    (∀i,s i∈AnisotropicContourRectangle.rectangle (1-c) (1+c) R) → ∀j,
    DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j)
  contour_integrable : ∀y∈Icc (-U) U,|y|≤2*R → R < |y| → ∀k : ℕ,k≤4 →
    Integrable (integrand χ L F y (line (1-c) (1+c) k))
  amplitude_envelope : ∀y∈Icc (-U) U,AnisotropicPrincipalErrorRemainder.Envelope L F c R Hm Hp y
  mass_integrable : IntegrableOn (mass L F c R Hm Hp) (Icc (-U) U)

/-- A literal package of F estimates is consumed without adding a principal-error hypothesis. -/
theorem exists_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(L : Fin 4 → ℝ) (F : Amplitude) (R V U : ℝ),
      ∀Hm Hp : Fin 4 → ℝ → (Fin 3 → ℝ) → ℝ,Data χ L F c R V U Hm Hp →
      ‖AnisotropicPrincipalShift.remainder χ L F (1-c) (1+c) R V U‖≤
        C*(q:ℝ)^(c+ε)*(∫y in Icc (-U) U,mass L F c R Hm Hp y)/V := by
  obtain ⟨C,hC,hb⟩ := AnisotropicPrincipalErrorRemainder.exists_mass_bound c ε hc hc2 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L F R V U Hm Hp h
  exact hb q hq χ hχ L h.scale_pos F R V U h.radius_nonneg h.normalization_pos Hm Hp
    h.holomorphic h.contour_integrable h.amplitude_envelope h.mass_integrable _ le_rfl

end DirichletWeylBound.AnisotropicPrincipalErrorData
