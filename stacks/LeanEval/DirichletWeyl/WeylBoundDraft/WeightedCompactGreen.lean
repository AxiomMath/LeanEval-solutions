module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedCompactPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedCompactGreen
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen CompactPoincareLaplacian
open CompactQuotientGreen MobiusLaplacian LaplacianProduct WeightedCompactPoincare
open MeasureTheory Complex Filter
open scoped Topology ContDiff ComplexConjugate

variable {q : ℕ}

/-- Full weighted unfolding uses the actual unitary multiplier, including conjugation. -/
theorem compact_unfold (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : Continuous φ)
    {F : UpperHalfPlane → ℂ} (hFc : Continuous F)
    (hA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z) :
    IntegrableOn (fun z => wseries ρ φ z * conj (F z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, wseries ρ φ z * conj (F z)) =
      ∫ z : UpperHalfPlane, φ z * conj (F z) := by
  have hi := CompactPoincareUnfolding.integrable_seed_pair hs hφ hFc
  have he : (fun z => wseries ρ φ z * conj (F z)) =
      (fun z => ∑' g : effectiveGamma0 q, φ (g • z : UpperHalfPlane) * conj (F (g • z))) := by
    funext z
    rw [wseries, ← tsum_mul_right]
    apply tsum_congr
    intro g
    rw [hA, map_mul, ← Complex.inv_eq_conj (hρ g)]
    dsimp [wterm, term]
    ring
  rw [he]
  exact ⟨CompactPoincareUnfolding.periodization_integrable q hi,
    CompactPoincareUnfolding.integral_periodization q hi⟩

/-- The true Laplacian preserves the exact nebentypus. -/
theorem Delta_automorphic (ρ : effectiveGamma0 q →* ℂ) {F : UpperHalfPlane → ℂ}
    (hF : ContDiffOn ℝ 2 (coord F) upper)
    (hA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z) :
    ∀ g : effectiveGamma0 q, ∀ z, Delta F (g • z) = ρ g * Delta F z := by
  intro g z
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  have he : coord F ∘ PoincareSeries.mobius a.val =ᶠ[𝓝 (z : ℂ)]
      (fun w => ρ (gamma0Projection q a) * coord F w) := by
    filter_upwards [upper_open.mem_nhds z.im_pos] with w hw
    change F (UpperHalfPlane.ofComplex (PoincareSeries.mobius a.val w)) =
      ρ (gamma0Projection q a) * F (UpperHalfPlane.ofComplex w)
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
  exact hl.symm.trans ((hypLap_congr he).trans
    (hypLap_const_mul (hF.contDiffAt (upper_open.mem_nhds z.im_pos)) _))

/-- Quotient weak Green for true unitary-character weighted compact Poincaré tests. -/
theorem weak_green (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {F : UpperHalfPlane → ℂ} (hF : ContDiffOn ℝ 2 (coord F) upper)
    (hA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z) :
    IntegrableOn (fun z => Delta (wseries ρ φ) z * conj (F z)) (gamma0Domain q) ∧
    IntegrableOn (fun z => wseries ρ φ z * conj (Delta F z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (wseries ρ φ) z * conj (F z)) =
      ∫ z in gamma0Domain q, wseries ρ φ z * conj (Delta F z) := by
  have hL := compact_unfold ρ hρ (support_hypLap hs) (smooth_hypLap hφ).continuous
    (continuous_of_coord hF.continuousOn) hA
  have hR := compact_unfold ρ hρ hs hφ.continuous (continuous_Delta hF) (Delta_automorphic ρ hF hA)
  simp_rw [Delta_wseries ρ hs hφ]
  refine ⟨hL.1, hR.1, ?_⟩
  rw [hL.2, hR.2]
  have hG := (CompactHyperbolicGreen.green hs hφ hF).2.2
  simpa only [coord_coe, Delta] using hG

theorem green (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    {φ ψ : ℂ → ℂ} (hφs : SeedSupport φ) (hψs : SeedSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    IntegrableOn (fun z => Delta (wseries ρ φ) z * conj (wseries ρ ψ z)) (gamma0Domain q) ∧
    IntegrableOn (fun z => wseries ρ φ z * conj (Delta (wseries ρ ψ) z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (wseries ρ φ) z * conj (wseries ρ ψ z)) =
      ∫ z in gamma0Domain q, wseries ρ φ z * conj (Delta (wseries ρ ψ) z) :=
  weak_green ρ hρ hφs hφ (contDiffOn_wchart ρ hψs (hψ.of_le (by simp))) (wseries_smul ρ ψ)

/-- Convergent actual weak eigenidentity, with the conjugated spectral eigenvalue. -/
theorem weak_eigenidentity (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    {φ : ℂ → ℂ} (hs : SeedSupport φ) (hφ : ContDiff ℝ ∞ φ)
    {F : UpperHalfPlane → ℂ} {ell : ℂ} (hF : ContDiffOn ℝ 2 (coord F) upper)
    (hA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z)
    (hE : ∀ z, Delta F z = ell * F z) :
    IntegrableOn (fun z => Delta (wseries ρ φ) z * conj (F z)) (gamma0Domain q) ∧
    IntegrableOn (fun z => wseries ρ φ z * conj (F z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (wseries ρ φ) z * conj (F z)) =
      conj ell * ∫ z in gamma0Domain q, wseries ρ φ z * conj (F z) := by
  have h := weak_green ρ hρ hs hφ hF hA
  refine ⟨h.1, (compact_unfold ρ hρ hs hφ.continuous (continuous_of_coord hF.continuousOn) hA).1, ?_⟩
  rw [h.2.2]
  simp_rw [hE, map_mul, show ∀ z, wseries ρ φ z * (conj ell * conj (F z)) =
    conj ell * (wseries ρ φ z * conj (F z)) from fun z => by ring]
  exact integral_const_mul _ _

end DirichletWeylBound.WeightedCompactGreen
