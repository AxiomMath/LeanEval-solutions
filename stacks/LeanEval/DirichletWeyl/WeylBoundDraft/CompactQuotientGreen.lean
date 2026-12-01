module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactHyperbolicGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactQuotientGreen
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen CompactPoincareLaplacian
open MobiusLaplacian CompactPoincareUnfolding Complex MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate

/-- Standard complex coordinate of a genuine function on H. -/
def coord (F : UpperHalfPlane → ℂ) (z : ℂ) : ℂ := F (UpperHalfPlane.ofComplex z)

/-- Actual negative hyperbolic Laplacian in the standard real coordinates. -/
def Delta (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ := hypLap (coord F) z

@[simp] theorem coord_coe (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : coord F z = F z := by
  simp [coord]

theorem continuous_of_coord {F : UpperHalfPlane → ℂ} (hF : ContinuousOn (coord F) upper) :
    Continuous F := by
  have h := hF.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  simpa only [Function.comp_def, coord_coe] using h

theorem continuous_Delta {F : UpperHalfPlane → ℂ} (hF : ContDiffOn ℝ 2 (coord F) upper) :
    Continuous (Delta F) :=
  (CompactC2Green.continuousOn_hypLap hF).comp_continuous UpperHalfPlane.continuous_coe
    (fun z => z.im_pos)

/-- Differentiating genuine automorphy preserves the actual hyperbolic Laplacian. -/
theorem Delta_automorphic (q : ℕ) {F : UpperHalfPlane → ℂ}
    (hF : ContDiffOn ℝ 2 (coord F) upper)
    (hA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = F z) :
    ∀ g : effectiveGamma0 q, ∀ z, Delta F (g • z) = Delta F z := by
  intro g z
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  have he : coord F ∘ PoincareSeries.mobius a.val =ᶠ[𝓝 (z : ℂ)] coord F := by
    filter_upwards [upper_open.mem_nhds z.im_pos] with w hw
    change F (UpperHalfPlane.ofComplex (PoincareSeries.mobius a.val w)) = F (UpperHalfPlane.ofComplex w)
    have hh : UpperHalfPlane.ofComplex (PoincareSeries.mobius a.val w) =
        a.val • UpperHalfPlane.ofComplex w := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
      exact (PoincareSeries.coe_smul_eq_mobius a.val ⟨w,hw⟩).symm
    rw [hh]
    exact hA (gamma0Projection q a) _
  have hp : PoincareSeries.mobius a.val z ∈ upper := by
    rw [coe_mobius]
    exact (a.val • z).im_pos
  have hl := hypLap_mobius a.val z.im_pos (hF.contDiffAt (upper_open.mem_nhds hp))
  rw [coe_mobius] at hl
  exact hl.symm.trans (hypLap_congr he)

theorem Delta_series (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ)
    (z : UpperHalfPlane) : Delta (series q φ) z = series q (hypLap φ) z := by
  have h := hypLap_chart q hs hφ z.im_pos
  simpa only [Delta, coord, chart, UpperHalfPlane.ofComplex_apply] using! h

/-- Quotient weak Green on compact Poincaré tests against any actual C² automorphic function. -/
theorem weak_green (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {F : UpperHalfPlane → ℂ} (hF : ContDiffOn ℝ 2 (coord F) upper)
    (hA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = F z) :
    IntegrableOn (fun z => Delta (series q φ) z * conj (F z)) (gamma0Domain q) ∧
    IntegrableOn (fun z => series q φ z * conj (Delta F z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (series q φ) z * conj (F z)) =
      ∫ z in gamma0Domain q, series q φ z * conj (Delta F z) := by
  have hL := compact_unfold q (support_hypLap hs) (smooth_hypLap hφ).continuous
    (continuous_of_coord hF.continuousOn) hA
  have hR := compact_unfold q hs hφ.continuous (continuous_Delta hF) (Delta_automorphic q hF hA)
  simp_rw [Delta_series q hs hφ]
  refine ⟨hL.1, hR.1, ?_⟩
  rw [hL.2, hR.2]
  have hG := (CompactHyperbolicGreen.green hs hφ hF).2.2
  simpa only [coord_coe, Delta] using hG

/-- Genuine Green symmetry for two full-group compact-seed Poincaré series. -/
theorem green (q : ℕ) {φ ψ : ℂ → ℂ} (hφs : SeedSupport φ) (hψs : SeedSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    IntegrableOn (fun z => Delta (series q φ) z * conj (series q ψ z)) (gamma0Domain q) ∧
    IntegrableOn (fun z => series q φ z * conj (Delta (series q ψ) z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (series q φ) z * conj (series q ψ z)) =
      ∫ z in gamma0Domain q, series q φ z * conj (Delta (series q ψ) z) :=
  weak_green q hφs hφ (contDiffOn_chart q hψs (hψ.of_le (by simp))) (series_smul q ψ)

/-- The weak eigenidentity has convergent quotient pairings and the correct conjugated eigenvalue. -/
theorem weak_eigenidentity (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {F : UpperHalfPlane → ℂ} {ell : ℂ} (hF : ContDiffOn ℝ 2 (coord F) upper)
    (hA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = F z)
    (hE : ∀ z, Delta F z = ell * F z) :
    IntegrableOn (fun z => Delta (series q φ) z * conj (F z)) (gamma0Domain q) ∧
    IntegrableOn (fun z => series q φ z * conj (F z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (series q φ) z * conj (F z)) =
      conj ell * ∫ z in gamma0Domain q, series q φ z * conj (F z) := by
  have h := weak_green q hs hφ hF hA
  refine ⟨h.1, (compact_unfold q hs hφ.continuous (continuous_of_coord hF.continuousOn) hA).1, ?_⟩
  rw [h.2.2]
  simp_rw [hE, map_mul, show ∀ z, series q φ z * (conj ell * conj (F z)) =
    conj ell * (series q φ z * conj (F z)) from fun z => by ring]
  exact integral_const_mul _ _

end DirichletWeylBound.CompactQuotientGreen
