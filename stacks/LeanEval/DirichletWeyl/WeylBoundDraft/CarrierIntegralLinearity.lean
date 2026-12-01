module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseIntegralJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierIntegralLinearity
open Complex Real Set MeasureTheory
open scoped ContDiff
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseIntegralJets

lemma integrable_joint {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ){G : Space→ℂ}{κ : ℝ→ℂ}
    (hG : ContDiff ℝ ∞ G)(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ)
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hbt : |b|≤T)
    (u r₁ r₂ x : ℝ)(a : Fin 3→ℝ)(z : Space) :
    Integrable (fun v : ℝ=>joint χ j l m G κ σ s T Δ b u r₁ r₂ x a (z,v)) := by
  have hc := ((contDiff_joint χ j l m hG hκ hs hΔ hDT hbt σ u r₁ r₂ x a).comp
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ=>z)).prodMk contDiff_id)).continuous
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hκc
  intro v hv
  by_contra hn
  exact hv (joint_zero χ j l m G κ σ s T Δ b u r₁ r₂ x a (z,v) (fun h=>hn h.2))

lemma sum {ι : Type*}(S : Finset ι){q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ){G : Space→ℂ}
    (hG : ContDiff ℝ ∞ G)(κ : ι→ℝ→ℂ)(hκ : ∀i∈S,ContDiff ℝ ∞ (κ i))(hκc : ∀i∈S,HasCompactSupport (κ i))
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hbt : |b|≤T)
    (u r₁ r₂ x : ℝ)(a : Fin 3→ℝ) :
    integrated χ j l m G (fun v=>∑i∈S,κ i v) σ s T Δ b u r₁ r₂ x a=
      fun z=>∑i∈S,integrated χ j l m G (κ i) σ s T Δ b u r₁ r₂ x a z := by
  funext z
  have hi (i)(hi : i∈S) := integrable_joint χ j l m hG (hκ i hi) (hκc i hi) σ hs hΔ hDT hbt u r₁ r₂ x a z
  unfold integrated joint
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum S hi

lemma norm_jet_sum_le {ι : Type*}(S : Finset ι){q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ){G : Space→ℂ}
    (hG : ContDiff ℝ ∞ G)(κ : ι→ℝ→ℂ)(hκ : ∀i∈S,ContDiff ℝ ∞ (κ i))(hκc : ∀i∈S,HasCompactSupport (κ i))
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hbt : |b|≤T)
    (u r₁ r₂ x : ℝ)(a : Fin 3→ℝ)(N : ℕ)(z : Space) :
    ‖iteratedFDeriv ℝ N (integrated χ j l m G (fun v=>∑i∈S,κ i v) σ s T Δ b u r₁ r₂ x a) z‖≤
      ∑i∈S,‖iteratedFDeriv ℝ N (integrated χ j l m G (κ i) σ s T Δ b u r₁ r₂ x a) z‖ := by
  rw [sum S χ j l m hG κ hκ hκc σ hs hΔ hDT hbt u r₁ r₂ x a,
    iteratedFDeriv_fun_sum_apply (fun i hi=>(contDiff_integrated χ j l m hG (hκ i hi) (hκc i hi) hs hΔ hDT hbt σ u r₁ r₂ x a).contDiffAt.of_le (by simp))]
  exact norm_sum_le _ _

end DirichletWeylBound.CarrierIntegralLinearity
