module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalShift
open Complex MeasureTheory Set ProductMellin AnisotropicHMellin
open AnisotropicPrincipalCoordinate AnisotropicContourRectangle AnisotropicPrincipalProduct

/-- The actual y-dependent contour error. On |y|>R every finite rectangle is pole-free;
on |y|≤R the full principal difference is retained rather than discarded. -/
def contourError {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (L : Fin 4 → ℝ)
    (F : Amplitude) (a b R y : ℝ) : ℂ := by
  classical
  exact if R < |y| then ∑j : Fin 4,∫u : Fin 3 → ℝ,error χ L F y (line a b j.val) j a b R u
    else (∫t : Space,integrand χ L F y (fun _=>b) t)-
      (∫t : Space,integrand χ L F y (fun _=>a) t)

/-- The remainder has exactly the original inverse-Mellin normalization and y measure. -/
def remainder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (L : Fin 4 → ℝ)
    (F : Amplitude) (a b R V U : ℝ) : ℂ :=
  (V:ℂ)⁻¹*((2*Real.pi:ℝ)^4:ℂ)⁻¹*∫y in Icc (-U) U,contourError χ L F a b R y

/-- Exact five-variable principal contour shift with all transverse boundaries, vertical tails
and small-y pole contributions explicitly retained. No estimate on the remainder is assumed. -/
theorem principal_eq_shift_add_remainder {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (L : Fin 4 → ℝ)
    (F : Amplitude) {a b R : ℝ} (ha : 1/2<a) (hab : a≤b) (hR : 0≤R) (V U : ℝ)
    (hF : ∀y∈Icc (-U) U,R < |y| → ∀s : Fin 4 → ℂ,(∀i,s i∈rectangle a b R) → ∀j,
      DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j))
    (hi : ∀k : ℕ,k≤4 → Integrable (fun p : Space×ℝ=>integrand χ L F p.2 (line a b k) p.1)
      (AnisotropicHExchange.measure U)) :
    IntegrableOn (contourError χ L F a b R) (Icc (-U) U) ∧
    AnisotropicPrincipal.principal χ L F (fun _=>b) V U=
      AnisotropicPrincipal.principal χ L F (fun _=>a) V U+remainder χ L F a b R V U := by
  have hia : Integrable (fun p : Space×ℝ=>integrand χ L F p.2 (fun _=>a) p.1)
      (AnisotropicHExchange.measure U) := by simpa only [line_four] using hi 4 le_rfl
  have hib : Integrable (fun p : Space×ℝ=>integrand χ L F p.2 (fun _=>b) p.1)
      (AnisotropicHExchange.measure U) := by simpa only [line_zero] using hi 0 (by norm_num)
  have hinner : IntegrableOn (fun y=>
      (∫t : Space,integrand χ L F y (fun _=>b) t)-
      (∫t : Space,integrand χ L F y (fun _=>a) t)) (Icc (-U) U) :=
    hib.integral_prod_right.sub hia.integral_prod_right
  have heq : (fun y=>
      (∫t : Space,integrand χ L F y (fun _=>b) t)-
      (∫t : Space,integrand χ L F y (fun _=>a) t))=ᵐ[volume.restrict (Icc (-U) U)]
        contourError χ L F a b R := by
    filter_upwards [(hi 0 (by norm_num)).prod_left_ae,(hi 1 (by norm_num)).prod_left_ae,
      (hi 2 (by norm_num)).prod_left_ae,(hi 3 (by norm_num)).prod_left_ae,
      (hi 4 (by norm_num)).prod_left_ae,ae_restrict_mem measurableSet_Icc] with y h0 h1 h2 h3 h4 hy
    by_cases hRy : R < |y|
    · have h := (AnisotropicPrincipalProduct.integral_shift hq χ hχ L F y ha hab hR hRy
        (hF y hy hRy) (by intro k hk;interval_cases k <;> assumption)).2
      rw [h]
      simp only [contourError,hRy,ite_true,add_sub_cancel_left]
    · simp only [contourError,hRy,ite_false]
  refine ⟨hinner.congr heq,?_⟩
  have hId : (∫p : Space×ℝ,integrand χ L F p.2 (fun _=>b) p.1 ∂AnisotropicHExchange.measure U)=
      (∫p : Space×ℝ,integrand χ L F p.2 (fun _=>a) p.1 ∂AnisotropicHExchange.measure U)+
      ∫y in Icc (-U) U,contourError χ L F a b R y := by
    simp only [AnisotropicHExchange.measure]
    rw [integral_prod_symm _ hib,integral_prod_symm _ hia,←integral_congr_ae heq,
      integral_sub hib.integral_prod_right hia.integral_prod_right]
    ring
  unfold AnisotropicPrincipal.principal remainder
  change _* (∫p : Space×ℝ,integrand χ L F p.2 (fun _=>b) p.1 ∂AnisotropicHExchange.measure U)=
    _* (∫p : Space×ℝ,integrand χ L F p.2 (fun _=>a) p.1 ∂AnisotropicHExchange.measure U)+_
  rw [hId]
  ring

/-- The actual shifted principal contribution preserves the transverse U/V gain. Its
explicit contour remainder is kept on the left side and has not been bounded away. -/
theorem exists_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) (hε1 : ε≤1) :
    ∃C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀ (F : Amplitude) (b R V U : ℝ),1-c≤b → 0≤R → 0<V → 1≤U →
      (∀y∈Icc (-U) U,R < |y| → ∀s : Fin 4 → ℂ,(∀i,s i∈rectangle (1-c) b R) → ∀j,
        DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j)) →
      (∀k : ℕ,k≤4 → Integrable (fun p : Space×ℝ=>integrand χ L F p.2 (line (1-c) b k) p.1)
        (AnisotropicHExchange.measure U)) →
      Continuous (fun p : Space×ℝ=>F (verticalLine (fun _=>1-c) p.1) p.2) →
      ∀ (g : Space → ℝ),(∀t,0≤g t) → ∀B : ℝ,
      Integrable (fun t : Space=>(1+‖t‖)^2*g t) → (∫t : Space,(1+‖t‖)^2*g t)≤B →
      (∀t y,y∈Icc (-U) U → ‖F (verticalLine (fun _=>1-c) t) y‖≤g t) →
      ‖AnisotropicPrincipal.principal χ L F (fun _=>b) V U-remainder χ L F (1-c) b R V U‖≤
        C*B*(∏i,L i^(1-c))*(q:ℝ)^(c+ε)*U^(1+ε)/V := by
  obtain ⟨C,hC,hb⟩ := AnisotropicPrincipalIntegral.exists_bound c ε hc hc2 hε hε1
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F b R V U hab hR hV hU hF hi hFc g hg B hgi hgB hfg
  have he := (principal_eq_shift_add_remainder hq χ hχ L F (by linarith) hab hR V U hF hi).2
  rw [he,add_sub_cancel_right]
  exact hb q hq χ hχ L hL F hFc g hg B V U hV hU hgi hgB hfg

end DirichletWeylBound.AnisotropicPrincipalShift
