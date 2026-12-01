module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEigenCuspExponentialDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothCuspUnscale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeakEigenCuspRealization
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open CuspNebentypus CuspBandRestriction CompactQuotientGreen
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- The derived weak-mode synthesis is literally the same continuous cusp function everywhere. -/
lemma cusp_eq (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (lam : ℝ)
    (hw : ClassicalSeedEigenEquation.Equation χ f lam)
    (hc : f∈CuspidalZeroModeClosed.closedSubmodule χ)
    (F : ℍ→ℂ) (hF : Continuous F) (hrep : representative χ f=ᵐ[volume] F)
    (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))
    (x y : ℝ) (hy : 0<y) :
    F (CuspScaling.scaling q (RationalCuspAtlas.matrix i)•ofComplex (⟨x,y⟩:ℂ))=
      WeakEigenCuspBesselSmooth.function χ f lam hw i hs (x,y) := by
  let g := CuspScaling.scaling q (RationalCuspAtlas.matrix i)
  let S := WeakEigenCuspBesselSmooth.function χ f lam hw i hs
  let U := SmoothCuspUnscale.unscale g S
  have hg : 0<g.val.det := by
    change 0<((CuspScaling.scaling q (RationalCuspAtlas.matrix i)).det:ℝ)
    rw [CuspScaling.scaling_det]
    norm_num
  have hS := WeakEigenCuspBesselSmooth.contDiffOn_function χ f lam hw i hs
  have hU : Continuous U := SmoothCuspUnscale.continuous g hg hS
  have ha : representative χ f=ᵐ[volume] U := by
    have h := PlaneHyperbolicAE.of_plane (WeakEigenCuspSmoothRepresentative.ae_eq χ f lam hw i hs hc)
    have ht := (measurePreserving_smul g⁻¹ (volume:Measure ℍ)).quasiMeasurePreserving.ae h
    filter_upwards [ht] with z hz
    have he (w : ℍ) : (⟨w.re,w.im⟩:ℂ)=(w:ℂ) := Complex.ext rfl rfl
    simpa only [pull,he,ofComplex_apply,smul_inv_smul,U,g,S,SmoothCuspUnscale.unscale] using hz
  have hEq := PlaneHyperbolicAE.eq_of_ae (hrep.symm.trans ha) hF hU
  rw [hEq]
  change U (g•ofComplex (⟨x,y⟩:ℂ))=S (x,y)
  simp only [U,SmoothCuspUnscale.unscale_smul,ComplexPlaneLaplacian.onH,
    ofComplex_apply_of_im_pos (z:=(⟨x,y⟩:ℂ)) hy,UpperHalfPlane.mk_re,UpperHalfPlane.mk_im]

end DirichletWeylBound.WeakEigenCuspRealization
