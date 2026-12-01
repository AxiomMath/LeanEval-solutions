module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedCompactPoincare
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactPoincareFiniteKernel
open HyperbolicQuotient CompactPoincareSeries CompactPoincareGeometry WeightedCompactPoincare
open MeasureTheory
variable {q : ℕ}

/-- The actual finite group transporters from one compact set to the seed support. -/
def active (φ : ℂ → ℂ) (hφ : SeedSupport φ) (K : Set UpperHalfPlane) (hK : IsCompact K) :
    Finset (effectiveGamma0 q) :=
  (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ:=effectiveGamma0 q) hK (compact_target hφ)).toFinset

lemma active_iff (φ : ℂ → ℂ) (hφ : SeedSupport φ) (K : Set UpperHalfPlane) (hK : IsCompact K)
    (a : effectiveGamma0 q) : a ∈ active φ hφ K hK ↔
      ((fun z => a • z) '' K ∩ UpperHalfPlane.coe ⁻¹' tsupport φ).Nonempty := by
  simp [active]

lemma term_zero (ρ : effectiveGamma0 q →* ℂ) (φ : ℂ → ℂ) (hφ : SeedSupport φ)
    (K : Set UpperHalfPlane) (hK : IsCompact K) {z : UpperHalfPlane} (hz : z ∈ K)
    (a : effectiveGamma0 q) (ha : a ∉ active φ hφ K hK) : wterm ρ φ a z=0 := by
  have h : φ (a • z : UpperHalfPlane)=0 := by
    by_contra hn
    exact ha ((active_iff φ hφ K hK a).mpr ⟨a • z,⟨z,hz,rfl⟩,subset_tsupport φ hn⟩)
  simp only [wterm,term,h,mul_zero]

/-- One genuine finite group set works uniformly on the entire compact observation set. -/
theorem series_eq_sum (ρ : effectiveGamma0 q →* ℂ) (φ : ℂ → ℂ) (hφ : SeedSupport φ)
    (K : Set UpperHalfPlane) (hK : IsCompact K) {z : UpperHalfPlane} (hz : z ∈ K) :
    wseries ρ φ z=∑ a ∈ active φ hφ K hK, wterm ρ φ a z :=
  tsum_eq_sum (term_zero ρ φ hφ K hK hz)

end DirichletWeylBound.CompactPoincareFiniteKernel
