module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicAbel
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicLRegularized
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaStripKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PeriodicLGrowth
open Complex MeasureTheory Filter Set Topology

variable (q : ℕ+) (A : ZMod q → ℂ)

def mean : ℂ := (∑ j : ZMod q,A j)/(q:ℂ)
def zeroMean (j : ZMod q) : ℂ := A j-mean q A

lemma sum_zeroMean : ∑ j : ZMod q,zeroMean q A j=0 := by
  simp only [zeroMean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mean]
  field_simp
  ring

lemma LFunction_decomposition {s : ℂ} (hs : 1<s.re) :
    ZMod.LFunction A s=ZMod.LFunction (zeroMean q A) s+mean q A*riemannZeta s := by
  have he : (fun n : ℕ=>A n)=(fun n : ℕ=>zeroMean q A n)+mean q A • (1 : ℕ → ℂ) := by
    funext n
    simp [zeroMean]
  rw [ZMod.LFunction_eq_LSeries A hs,he,LSeries_add
    (ZMod.LSeriesSummable_of_one_lt_re (zeroMean q A) hs)
    ((LSeriesSummable_one_iff.mpr hs).smul (mean q A)),LSeries_smul,LSeries_one_eq_riemannZeta hs,
    ←ZMod.LFunction_eq_LSeries (zeroMean q A) hs]

/-- The actual entire regularization is the zero-mean Abel part plus its genuine zeta pole part. -/
lemma regularized_decomposition (s : ℂ) :
    PeriodicLRegularized.regularized q A s=
      (s-1)*ZMod.LFunction (zeroMean q A) s+mean q A*riemannZeta₁ s := by
  have hd : Differentiable ℂ (fun s : ℂ=>(s-1)*ZMod.LFunction (zeroMean q A) s+
      mean q A*riemannZeta₁ s) :=
    ((differentiable_id.sub_const 1).mul (ZMod.differentiable_LFunction_of_sum_zero (sum_zeroMean q A))).add
      (differentiable_riemannZeta₁.const_mul (mean q A))
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜:=ℂ)
    (DifferentiableOn.analyticOnNhd (PeriodicLRegularized.differentiable_regularized q A).differentiableOn isOpen_univ)
    (DifferentiableOn.analyticOnNhd hd.differentiableOn isOpen_univ) isPreconnected_univ (z₀:=2) (mem_univ _) ?_ (mem_univ s)
  refine eventually_of_mem ((Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
    (by norm_num : 1<(2:ℂ).re)) (fun z (hz : 1<z.re)=>?_)
  have hz1 : z ≠ 1 := by intro he; simp [he] at hz
  have hr : riemannZeta₁ z=(z-1)*riemannZeta z := by
    rw [riemannZeta_eq_inv_sub_mul hz1]
    field_simp
  dsimp only
  rw [PeriodicLRegularized.regularized_eq q A hz1,LFunction_decomposition q A hz,hr]
  ring

/-- Quadratic growth of every actual periodic regularization on the positive quarter-plane. -/
lemma exists_regularized_bound : ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, (1/4:ℝ)≤s.re →
    ‖PeriodicLRegularized.regularized q A s‖≤C*(1+‖s‖)^2 := by
  let B : ℝ := 4*(q:ℝ)*PeriodicAbel.bound (zeroMean q A)
  have hB : 0≤B := mul_nonneg (by positivity) (PeriodicAbel.bound_nonneg _)
  refine ⟨B+5*‖mean q A‖+1,by positivity,?_⟩
  intro s hs
  have hb := PeriodicAbel.norm_LFunction_le_modulus_mul_norm_div (zeroMean q A) (sum_zeroMean q A)
    (by norm_num : (0:ℝ)<1/4) hs
  have hb' : ‖ZMod.LFunction (zeroMean q A) s‖≤B*(1+‖s‖) := by
    dsimp [B] at *
    nlinarith [PeriodicAbel.bound_nonneg (zeroMean q A)]
  have hz := ZetaStripKernel.norm_regularized_le hs
  rw [regularized_decomposition]
  calc
    _ ≤ ‖s-1‖*‖ZMod.LFunction (zeroMean q A) s‖+‖mean q A‖*‖riemannZeta₁ s‖ := by
      simpa only [norm_mul] using norm_add_le ((s-1)*ZMod.LFunction (zeroMean q A) s) (mean q A*riemannZeta₁ s)
    _ ≤ (1+‖s‖)*(B*(1+‖s‖))+‖mean q A‖*(5*(1+‖s‖)^2) := by
      gcongr
      simpa only [norm_one,add_comm] using norm_sub_le s (1:ℂ)
    _ ≤ _ := by nlinarith [sq_nonneg (1+‖s‖)]

end DirichletWeylBound.PeriodicLGrowth
