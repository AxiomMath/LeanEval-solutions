module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedCompactGreen
public import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactQuotientL2
open HyperbolicQuotient CompactPoincareSeries WeightedCompactPoincare
open MeasureTheory Complex
open scoped Pointwise

/-- The actual selected fundamental domain is open. -/
theorem isOpen_domain (q : ℕ) : IsOpen (gamma0Domain q) := by
  apply isOpen_iUnion
  intro i
  obtain ⟨a, ha⟩ := effectiveProjection_surjective ((Quotient.out i)⁻¹)
  rw [← ha]
  exact (Homeomorph.smul (a : GL (Fin 2) ℝ)).isOpenMap _ ModularGroup.isOpen_fdo

/-- The genuine hyperbolic fundamental-domain Hilbert space. -/
abbrev DomainL2 (q : ℕ) := Lp ℂ 2 (volume.restrict (gamma0Domain q))

/-- Unitary weighted compact Poincaré tests are genuinely square integrable. -/
theorem wseries_memLp {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)
    (hρ : ∀ g, ‖ρ g‖ = 1) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) (hφ : Continuous φ) :
    MemLp (wseries ρ φ) 2 (volume.restrict (gamma0Domain q)) := by
  have hc := continuous_wseries ρ hs hφ
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi := (WeightedCompactGreen.compact_unfold ρ hρ hs hφ hc
    (wseries_smul ρ φ)).1.norm
  simpa only [norm_mul, norm_conj, ← pow_two] using hi

/-- Only the identity summand can meet a seed supported in this open domain. -/
theorem wseries_eq_on_domain {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)
    {φ : ℂ → ℂ} (hs : tsupport φ ⊆ UpperHalfPlane.coe '' gamma0Domain q)
    {z : UpperHalfPlane} (hz : z ∈ gamma0Domain q) : wseries ρ φ z = φ z := by
  classical
  rw [wseries, tsum_eq_single (1 : effectiveGamma0 q)]
  · simp [wterm, term]
  · intro g hg
    suffices φ (g • z : UpperHalfPlane) = 0 by simp [wterm, term, this]
    by_contra hn
    obtain ⟨w, hw, he⟩ := hs (subset_tsupport φ hn)
    have hw' : g • z ∈ gamma0Domain q := by
      have : w = g • z := UpperHalfPlane.ext he
      simpa [this] using hw
    exact hg (eq_one_of_subgroupDomain _ g hz hw')

/-- The actual weighted test as an element of the domain Hilbert space. -/
def testClass {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)
    (hρ : ∀ g, ‖ρ g‖ = 1) {φ : ℂ → ℂ}
    (hs : SeedSupport φ) (hφ : Continuous φ) : DomainL2 q :=
  (wseries_memLp ρ hρ hs hφ).toLp (wseries ρ φ)

end DirichletWeylBound.CompactQuotientL2
