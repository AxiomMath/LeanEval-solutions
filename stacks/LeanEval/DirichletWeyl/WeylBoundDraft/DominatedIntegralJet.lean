module

public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.DominatedIntegralJet
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Genuine all-order differentiation under a noncompact integral, from actual uniformly
dominated partial derivatives. This is the Taylor-series form of the classical dominated rule. -/
theorem hasFTaylorSeries (F : ℝ → H → ℂ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (hmeas : ∀ (k : ℕ) (x : H), AEStronglyMeasurable (fun t => iteratedFDeriv ℝ k (F t) x))
    (hbound : ∀ k : ℕ, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ (t : ℝ) (x : H), ‖iteratedFDeriv ℝ k (F t) x‖ ≤ g t) :
    HasFTaylorSeriesUpTo ∞ (fun x => ∫ t : ℝ,F t x)
      (fun x k => ∫t : ℝ,iteratedFDeriv ℝ k (F t) x) := by
  have hi (k : ℕ) (x : H) : Integrable (fun t => iteratedFDeriv ℝ k (F t) x) := by
    obtain ⟨g,hg,hgF⟩ := hbound k
    exact hg.mono' (hmeas k x) (Eventually.of_forall (fun t => hgF t x))
  have hd (k : ℕ) (x : H) :
      HasFDerivAt (fun y => ∫ t : ℝ, iteratedFDeriv ℝ k (F t) y)
        (∫ t : ℝ, iteratedFDeriv ℝ (k+1) (F t) x).curryLeft x := by
    let L : (H [×(k+1)]→L[ℝ] ℂ) ≃ₗᵢ[ℝ] (H →L[ℝ] H [×k]→L[ℝ] ℂ) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => H) ℂ
    obtain ⟨g,hg,hgF⟩ := hbound (k+1)
    have hc : AEStronglyMeasurable (fun t => L (iteratedFDeriv ℝ (k+1) (F t) x)) :=
      L.continuous.comp_aestronglyMeasurable (hmeas (k+1) x)
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
      (F := fun y t => iteratedFDeriv ℝ k (F t) y)
      (F' := fun y t => L (iteratedFDeriv ℝ (k+1) (F t) y))
      (Filter.univ_mem) (Eventually.of_forall (hmeas k)) (hi k x) hc
      (Eventually.of_forall (fun t y _ => (L.norm_map _).trans_le (hgF t y))) hg
      (Eventually.of_forall (fun t y _ => (hF t).ftaylorSeries.fderiv k (by exact_mod_cast ENat.natCast_lt_top k) y))
    have hcomm := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := volume)
      (E := H [×(k+1)]→L[ℝ] ℂ) (F := H →L[ℝ] H [×k]→L[ℝ] ℂ)
      L.toLinearIsometry (fun t : ℝ => iteratedFDeriv ℝ (k+1) (F t) x)
    change (∫ t : ℝ, L (iteratedFDeriv ℝ (k+1) (F t) x)) =
      L (∫ t : ℝ, iteratedFDeriv ℝ (k+1) (F t) x) at hcomm
    change HasFDerivAt _ (L (∫ t : ℝ, iteratedFDeriv ℝ (k+1) (F t) x)) x
    rw [← hcomm]
    exact hd
  constructor
  · intro x
    rw [ContinuousMultilinearMap.curry0_apply,ContinuousMultilinearMap.integral_apply (hi 0 x)]
    simp
  · intro k _ x
    exact hd k x
  · intro k _
    have hdiff : Differentiable ℝ (fun x => ∫ t : ℝ, iteratedFDeriv ℝ k (F t) x) :=
      fun x => (hd k x).differentiableAt
    exact hdiff.continuous

lemma jet_eq (F : ℝ → H → ℂ) (hF : ∀t,ContDiff ℝ ∞ (F t))
    (hmeas : ∀(k : ℕ) (x : H),AEStronglyMeasurable (fun t => iteratedFDeriv ℝ k (F t) x))
    (hbound : ∀k : ℕ,∃g : ℝ → ℝ,Integrable g ∧ ∀(t : ℝ) (x : H),‖iteratedFDeriv ℝ k (F t) x‖≤g t)
    (N : ℕ) (x : H) :
    iteratedFDeriv ℝ N (fun x => ∫t : ℝ,F t x) x=∫t : ℝ,iteratedFDeriv ℝ N (F t) x :=
  ((hasFTaylorSeries F hF hmeas hbound).eq_iteratedFDeriv (m:=N) (by simp) x).symm

lemma contDiff_integral (F : ℝ → H → ℂ) (hF : ∀t,ContDiff ℝ ∞ (F t))
    (hmeas : ∀(k : ℕ) (x : H),AEStronglyMeasurable (fun t => iteratedFDeriv ℝ k (F t) x))
    (hbound : ∀k : ℕ,∃g : ℝ → ℝ,Integrable g ∧ ∀(t : ℝ) (x : H),‖iteratedFDeriv ℝ k (F t) x‖≤g t) :
    ContDiff ℝ ∞ (fun x => ∫t : ℝ,F t x) := (hasFTaylorSeries F hF hmeas hbound).contDiff

end DirichletWeylBound.DominatedIntegralJet
