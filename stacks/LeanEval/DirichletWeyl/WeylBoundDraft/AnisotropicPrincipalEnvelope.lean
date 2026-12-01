module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalCoordinate

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPrincipalEnvelope
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin

/-- Exact anisotropic scale on any real transverse section, including horizontal boundaries. -/
lemma norm_factor (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (s : Fin 4 → ℂ) :
    ‖MellinScaling.factor L s‖=∏i,L i^((s i).re) := by
  rw [MellinScaling.factor,Complex.norm_exp]
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (hL i)]
  congr 1
  ring

/-- Only the amplitude carries transverse decay or y concentration. All scale and growth factors
are displayed, with no derivative in the extra y direction. -/
def weight (L : Fin 4 → ℝ) (F : Amplitude) (s : Fin 4 → ℂ) (y : ℝ) : ℝ :=
  (∏i,L i^((s i).re))*(1+‖s‖+|y|)^8*‖F s y‖

lemma weight_nonneg (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (s : Fin 4 → ℂ) (y : ℝ) : 0≤weight L F s y := by
  unfold weight
  exact mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _))
    (by positivity)) (norm_nonneg _)

/-- Literal horizontal-coordinate integrands admit an amplitude-only majorant with the exact
four pole distances. The q phase has norm one and all Mellin scale factors are retained. -/
theorem exists_coordinate_bound (a ε : ℝ) (ha : 1/2<a) (ha1 : a≤1) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀(F : Amplitude) (s : Fin 4 → ℂ) (j : Fin 4) (z : ℂ) (R y : ℝ),
      (∀i,a≤(Function.update s j z i).re) → (∀i,|(Function.update s j z i).im|≤R) → R < |y| →
      ‖AnisotropicPrincipalRectangle.coordinate χ L F s j y z‖≤
        C*(q:ℝ)^(1-a+ε)/( |y|-R)^4*weight L F (Function.update s j z) y := by
  obtain ⟨C,hC,hb⟩ := AnisotropicPrincipalSeparation.exists_rectangle_bound a ε ha ha1 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F s j z R y hre him hy
  rw [AnisotropicPrincipalRectangle.coordinate,norm_mul,norm_mul,norm_mul,norm_qphase,norm_factor L hL,mul_one]
  calc
    _ ≤ (‖F (Function.update s j z) y‖*(∏i,L i^((Function.update s j z i).re)))*
        (C*(q:ℝ)^(1-a+ε)*(1+‖Function.update s j z‖+|y|)^8/(|y|-R)^4) :=
      mul_le_mul_of_nonneg_left (hb q hq χ hχ _ hre R y him hy)
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _)))
    _ = _ := by unfold weight;ring

/-- All full mixed vertical integrands, including exterior transverse tails and small y,
are dominated by explicit F weights with no holomorphy or localization premise. -/
theorem exists_integrand_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀(L : Fin 4 → ℝ),(∀i,0<L i) →
      ∀(F : Amplitude) (σ : Fin 4 → ℝ),(∀i,σ i=1-c ∨ σ i=1+c) → ∀t : Space,∀y : ℝ,
      ‖AnisotropicPrincipalCoordinate.integrand χ L F y σ t‖≤
        C*(q:ℝ)^(c+ε)/c^4*weight L F (verticalLine σ t) y := by
  obtain ⟨C,hC,hb⟩ := AnisotropicPrincipalSeparation.exists_mixed_bound c ε hc hc2 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ L hL F σ hσ t y
  have hs (i : Fin 4) : (verticalLine σ t i).re=1-c ∨ (verticalLine σ t i).re=1+c := by
    simpa [verticalLine] using hσ i
  rw [AnisotropicPrincipalCoordinate.integrand,norm_mul,norm_kernel q L hL]
  calc
    _ ≤ (‖F (verticalLine σ t) y‖*(∏i,L i^(σ i)))*
        (C*(q:ℝ)^(c+ε)*(1+‖verticalLine σ t‖+|y|)^8/c^4) :=
      mul_le_mul_of_nonneg_left (hb q hq χ hχ _ hs y)
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _)))
    _ = _ := by
      unfold weight
      have hre (i : Fin 4) : (verticalLine σ t i).re=σ i := by simp [verticalLine]
      simp only [hre]
      ring

end DirichletWeylBound.AnisotropicPrincipalEnvelope
