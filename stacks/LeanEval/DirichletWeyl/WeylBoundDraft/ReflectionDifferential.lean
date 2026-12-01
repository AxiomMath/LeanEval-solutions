module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactEuclideanGreen

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionDifferential
open Complex CompactEuclideanGreen CompactPoincareSeries
open scoped ContDiff ComplexConjugate

/-- The genuine real-linear plane reflection extending the upper-half-plane J action. -/
def plane : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)

@[simp] lemma plane_apply (z : ℂ) : plane z = -conj z := rfl
@[simp] lemma plane_involutive (z : ℂ) : plane (plane z)=z := by simp
@[simp] lemma plane_im (z : ℂ) : (plane z).im=z.im := by simp

lemma support {φ : ℂ → ℂ} (hs : SeedSupport φ) : SeedSupport (φ ∘ plane) := by
  refine ⟨hs.1.comp_homeomorph plane.toHomeomorph,?_⟩
  change tsupport (φ ∘ plane.toHomeomorph) ⊆ upper
  rw [tsupport_comp_eq_preimage φ plane.toHomeomorph]
  intro z hz
  have h := hs.2 hz
  change 0 < (plane z).im at h
  change 0 < z.im
  simpa only [plane_im] using h

lemma smooth {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (φ ∘ plane) :=
  hφ.comp plane.contDiff

/-- Exact directional chain rule for the fixed real-linear reflection. -/
lemma D_comp {φ : ℂ → ℂ} (hφ : Differentiable ℝ φ) (v : ℂ) :
    D (φ ∘ plane) v = (D φ (plane v)) ∘ plane := by
  funext z
  rw [D,fderiv_comp z (hφ _) plane.differentiable.differentiableAt]
  simp only [ContinuousLinearMap.comp_apply,plane.fderiv]
  rfl

lemma DD_comp {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (v : ℂ) :
    D (D (φ ∘ plane) v) v = D (D φ (plane v)) (plane v) ∘ plane := by
  rw [D_comp (hφ.differentiable (by simp)),D_comp ((smooth_D hφ _).differentiable (by simp))]

lemma D_neg_direction (φ : ℂ → ℂ) (v : ℂ) : D φ (-v) = -D φ v := by
  funext z
  simp only [D,map_neg,Pi.neg_apply]

/-- The literal negative Euclidean Laplacian commutes with the genuine reflection. -/
lemma lap_comp {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    lap (φ ∘ plane) = lap φ ∘ plane := by
  funext z
  unfold lap
  rw [DD_comp hφ 1,DD_comp hφ I]
  simp only [Function.comp_apply,plane_apply,map_one,Complex.conj_I,neg_neg]
  simp only [D_neg_direction,Pi.neg_apply]
  simp only [D,fderiv_neg,neg_apply,neg_neg]

/-- The literal hyperbolic Laplacian commutes as reflection fixes the height. -/
lemma hypLap_comp {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    hypLap (φ ∘ plane) = hypLap φ ∘ plane := by
  funext z
  simp only [hypLap,lap_comp hφ,Function.comp_apply,plane_im]

end DirichletWeylBound.ReflectionDifferential
