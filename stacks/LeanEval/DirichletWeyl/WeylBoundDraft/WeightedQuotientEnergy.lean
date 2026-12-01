module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedCompactGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientEnergyCoordinates

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedQuotientEnergy
open HyperbolicQuotient CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open CompactHyperbolicGreen MobiusLaplacian LaplacianProduct MeasureTheory Complex
open WeightedCompactPoincare CompactQuotientEnergyCoordinates
open scoped Topology ContDiff ComplexConjugate
variable {q : ℕ}

/-- The literal Euclidean gradient pairing, with no hyperbolic density hidden in it. -/
def flatPair (F G : UpperHalfPlane → ℂ) (w : ℂ) : ℂ :=
  D (coord F) 1 w * conj (D (coord G) 1 w) +
    D (coord F) I w * conj (D (coord G) I w)

def pairSeed (ρ : effectiveGamma0 q →* ℂ) (φ ψ : ℂ → ℂ) (w : ℂ) : ℂ :=
  φ w * conj (wchart ρ ψ w)

theorem pairSeed_support (ρ : effectiveGamma0 q →* ℂ) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) (ψ : ℂ → ℂ) : SeedSupport (pairSeed ρ φ ψ) := support_pair hs _

theorem pairSeed_smooth (ρ : effectiveGamma0 q →* ℂ) {φ ψ : ℂ → ℂ}
    (hφs : SeedSupport φ) (hψs : SeedSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (pairSeed ρ φ ψ) :=
  smooth_pair hφs hφ (contDiffOn_wchart ρ hψs hψ)

/-- The product cancels the unitary character and periodizes without a multiplier. -/
theorem series_pairSeed (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    (φ ψ : ℂ → ℂ) (z : UpperHalfPlane) :
    series q (pairSeed ρ φ ψ) z = wseries ρ φ z * conj (wseries ρ ψ z) := by
  unfold series pairSeed term
  simp only [wchart, UpperHalfPlane.ofComplex_apply]
  simp_rw [wseries_smul ρ ψ, map_mul, ← Complex.inv_eq_conj (hρ _)]
  change (∑' g : effectiveGamma0 q, φ (g • z : UpperHalfPlane) *
    ((ρ g)⁻¹ * conj (wseries ρ ψ z))) = _
  simp_rw [← mul_assoc, mul_comm (φ _) ((ρ _)⁻¹)]
  exact tsum_mul_right

theorem hypLap_pair {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    hypLap (fun w => f w * conj (g w)) z =
      hypLap f z * conj (g z) + f z * conj (hypLap g z) -
        2 * (z.im : ℂ)^2 * (D f 1 z * conj (D g 1 z) + D f I z * conj (D g I z)) := by
  have hc : ContDiffAt ℝ 2 (fun w => conj (g w)) z :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.contDiffAt.comp z hg
  rw [hypLap, lap_mul hf hc, lap_star]
  simp only [D_star, hypLap, map_mul, map_pow, conj_ofReal]
  ring

theorem Delta_pairSeed (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    {φ ψ : ℂ → ℂ} (hφs : SeedSupport φ) (hψs : SeedSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (z : UpperHalfPlane) :
    Delta (series q (pairSeed ρ φ ψ)) z =
      Delta (wseries ρ φ) z * conj (wseries ρ ψ z) +
      wseries ρ φ z * conj (Delta (wseries ρ ψ) z) -
        2 * ((z.im : ℂ)^2 * flatPair (wseries ρ φ) (wseries ρ ψ) z) := by
  have he : coord (series q (pairSeed ρ φ ψ)) =
      fun w => coord (wseries ρ φ) w * conj (coord (wseries ρ ψ) w) := by
    funext w
    exact series_pairSeed ρ hρ φ ψ _
  rw [Delta, he]
  have hf : ContDiffOn ℝ 2 (coord (wseries ρ φ)) upper :=
    contDiffOn_wchart ρ hφs (hφ.of_le (by simp))
  have hg : ContDiffOn ℝ 2 (coord (wseries ρ ψ)) upper :=
    contDiffOn_wchart ρ hψs (hψ.of_le (by simp))
  simpa only [coord_coe, Delta, flatPair, mul_assoc] using!
    hypLap_pair (hf.contDiffAt (upper_open.mem_nhds z.im_pos))
      (hg.contDiffAt (upper_open.mem_nhds z.im_pos))

/-- Genuine Green energy pairing with both integrability assertions in literal dxdy coordinates. -/
theorem energy_dxdy (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)
    {φ ψ : ℂ → ℂ} (hφs : SeedSupport φ) (hψs : SeedSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    IntegrableOn (fun z => Delta (wseries ρ φ) z * conj (wseries ρ ψ z)) (gamma0Domain q) ∧
    IntegrableOn (flatPair (wseries ρ φ) (wseries ρ ψ)) (UpperHalfPlane.coe '' gamma0Domain q) ∧
    (∫ z in gamma0Domain q, Delta (wseries ρ φ) z * conj (wseries ρ ψ z)) =
      ∫ w in UpperHalfPlane.coe '' gamma0Domain q, flatPair (wseries ρ φ) (wseries ρ ψ) w := by
  have hG := WeightedCompactGreen.green ρ hρ hφs hψs hφ hψ
  have hQ := CompactQuotientEnergy.integral_Delta_series q
    (pairSeed_support ρ hφs ψ) (pairSeed_smooth ρ hφs hψs hφ hψ)
  let A := fun z => Delta (wseries ρ φ) z * conj (wseries ρ ψ z)
  let B := fun z => wseries ρ φ z * conj (Delta (wseries ρ ψ) z)
  let Q := Delta (series q (pairSeed ρ φ ψ))
  let R := fun z : UpperHalfPlane => (z.im : ℂ)^2 * flatPair (wseries ρ φ) (wseries ρ ψ) z
  have he : R = fun z => (A z+B z-Q z)/2 := by
    funext z
    have h := Delta_pairSeed ρ hρ hφs hψs hφ hψ z
    dsimp [A, B, Q, R]
    linear_combination h/2
  have hi : IntegrableOn R (gamma0Domain q) := by
    rw [he]
    exact ((hG.1.add hG.2.1).sub hQ.1).div_const 2
  refine ⟨hG.1, (integrableOn_height_sq_iff _ (measurableSet_gamma0Domain q)).mp hi, ?_⟩
  rw [← integral_height_sq_on _ (measurableSet_gamma0Domain q)]
  change (∫ z in gamma0Domain q, A z) = ∫ z in gamma0Domain q, R z
  have hAi : IntegrableOn A (gamma0Domain q) := hG.1
  have hBi : IntegrableOn B (gamma0Domain q) := hG.2.1
  have hAB : IntegrableOn (fun z => A z + B z) (gamma0Domain q) := hAi.add hBi
  have hQi : IntegrableOn Q (gamma0Domain q) := hQ.1
  rw [he, integral_div, integral_sub hAB hQi, integral_add hAi hBi]
  change (∫ z in gamma0Domain q, A z) =
    ((∫ z in gamma0Domain q, A z)+(∫ z in gamma0Domain q, B z)-
      (∫ z in gamma0Domain q, Q z))/2
  have hz : (∫ z in gamma0Domain q, Q z) = 0 := hQ.2
  have hab : (∫ z in gamma0Domain q, A z) = ∫ z in gamma0Domain q, B z := hG.2.2
  rw [hz, ← hab]
  ring

end DirichletWeylBound.WeightedQuotientEnergy
