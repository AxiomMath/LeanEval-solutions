module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactOrbitMass
open HyperbolicQuotient CompactPoincareGeometry MeasureTheory
open scoped ENNReal Pointwise
variable {q : ℕ}

/-- Actual proper discontinuity supplies a finite compact self-intersection set. -/
def transporters (K : Set UpperHalfPlane) (hK : IsCompact K) : Finset (effectiveGamma0 q) :=
  (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := effectiveGamma0 q) hK hK).toFinset

theorem transporter_mem (K : Set UpperHalfPlane) (hK : IsCompact K)
    (g : effectiveGamma0 q) : g ∈ transporters (q := q) K hK ↔
      ((fun z => g • z) '' K ∩ K).Nonempty := by
  simp [transporters]

/-- Every orbit has uniformly bounded multiplicity in a fixed compact set. -/
theorem orbit_sum_le (K : Set UpperHalfPlane) (hK : IsCompact K)
    (f : UpperHalfPlane → ℝ≥0∞) (hf : ∀ g : effectiveGamma0 q, ∀ z, f (g • z) = f z)
    (z : UpperHalfPlane) :
    (∑' g : effectiveGamma0 q, K.indicator f (g • z)) ≤ (transporters (q := q) K hK).card * f z := by
  classical
  by_cases he : ∃ g : effectiveGamma0 q, g • z ∈ K
  · obtain ⟨g0,hg0⟩ := he
    have hin (g : effectiveGamma0 q) (hg : g • z ∈ K) : g*g0⁻¹ ∈ transporters (q := q) K hK := by
      apply (transporter_mem K hK _).mpr
      exact ⟨g • z,⟨⟨g0 • z,hg0,by simp [mul_smul]⟩,hg⟩⟩
    have hfin : Set.Finite {g : effectiveGamma0 q | g • z ∈ K} := by
      apply ((transporters (q := q) K hK).finite_toSet.preimage
        (f := fun g : effectiveGamma0 q => g*g0⁻¹) (mul_left_injective g0⁻¹).injOn).subset
      exact hin
    let s := hfin.toFinset
    have hcard : s.card ≤ (transporters (q := q) K hK).card := by
      calc
        s.card = (s.image (fun g => g*g0⁻¹)).card := (Finset.card_image_of_injective _ (mul_left_injective g0⁻¹)).symm
        _ ≤ _ := Finset.card_le_card (by
          intro g hg
          obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
          exact hin a (hfin.mem_toFinset.mp ha))
    rw [tsum_eq_sum (s := s) (fun g hg => Set.indicator_of_notMem
      (show g • z ∉ K from fun h => hg (hfin.mem_toFinset.mpr h)) f)]
    have hs : (∑ g ∈ s, K.indicator f (g • z)) = s.card * f z := by
      calc
        _ = ∑ g ∈ s, f z := Finset.sum_congr rfl (fun g hg => by
          rw [Set.indicator_of_mem (show g • z ∈ K from hfin.mem_toFinset.mp hg),hf g z])
        _ = _ := by simp
    rw [hs]
    exact mul_le_mul' (by exact_mod_cast hcard) le_rfl
  · have hz (g : effectiveGamma0 q) : g • z ∉ K := fun h => he ⟨g,h⟩
    simp only [Set.indicator_of_notMem (hz _),tsum_zero,zero_le]

/-- A proved local L² precursor: compact invariant mass is controlled by genuine quotient mass. -/
theorem compact_lintegral_le (K : Set UpperHalfPlane) (hK : IsCompact K)
    (f : UpperHalfPlane → ℝ≥0∞) (hfm : Measurable f)
    (hf : ∀ g : effectiveGamma0 q, ∀ z, f (g • z) = f z) :
    (∫⁻ z in K, f z) ≤ (transporters (q := q) K hK).card * ∫⁻ z in gamma0Domain q, f z := by
  have hp := (gamma0Domain_fundamental q).lintegral_eq_tsum'' (K.indicator f)
  rw [lintegral_indicator hK.isClosed.measurableSet] at hp
  have hm (g : effectiveGamma0 q) : Measurable (fun z : UpperHalfPlane => K.indicator f (g • z)) :=
    (hfm.indicator hK.isClosed.measurableSet).comp (measurable_const_smul g)
  rw [hp,← lintegral_tsum (fun g => (hm g).aemeasurable),
    ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono (orbit_sum_le K hK f hf)

end DirichletWeylBound.CompactOrbitMass
