module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactOrbitL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedGradientL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareUnfolding

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalL2Unfolding
open HyperbolicQuotient CompactPoincareSeries WeightedCompactPoincare
open WeightedGradientL2 CompactQuotientL2 CuspidalZeroMode EffectiveNebentypus
open MeasureTheory
open scoped ComplexConjugate
variable {q : ℕ}

/-- Weighted full-group unfolding needs integrability of the actual seed pair, not continuity
of the automorphic function. -/
theorem weighted_unfold_of_integrable (ρ : effectiveGamma0 q →* ℂ)
    (hρ : ∀ g, ‖ρ g‖ = 1) (φ : ℂ → ℂ) (F : UpperHalfPlane → ℂ)
    (hA : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z)
    (hi : Integrable (fun z : UpperHalfPlane => φ z * conj (F z))) :
    IntegrableOn (fun z => wseries ρ φ z * conj (F z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, wseries ρ φ z * conj (F z)) =
      ∫ z : UpperHalfPlane, φ z * conj (F z) := by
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

/-- A genuine quotient L² representative pairs integrably with each original smooth seed.
The local L² fact comes from the actual finite compact orbit multiplicity theorem. -/
theorem seed_pair_integrable (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (φ : SmoothSeed) :
    Integrable (fun z : UpperHalfPlane => φ.val z * conj (representative χ f z)) := by
  let K : Set UpperHalfPlane := UpperHalfPlane.coe ⁻¹' tsupport φ.val
  have hK : IsCompact K := compact_target φ.property.1
  have hc : Continuous (fun z : UpperHalfPlane => φ.val z) :=
    φ.property.2.continuous.comp UpperHalfPlane.continuous_coe
  have hs : HasCompactSupport (fun z : UpperHalfPlane => φ.val z) :=
    HasCompactSupport.of_support_subset_isCompact hK
      (fun _ hz => subset_tsupport φ.val hz)
  have hp : MemLp (fun z : UpperHalfPlane => φ.val z) 2 (volume.restrict K) :=
    (hc.memLp_of_hasCompactSupport hs).restrict K
  have hf := CompactOrbitL2.memLp_compact χ f K hK
  have hi : Integrable (fun z : UpperHalfPlane => φ.val z * conj (representative χ f z))
      (volume.restrict K) := hp.integrable_mul hf.star
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero hi
  intro z hz
  have hzero : φ.val z = 0 := by
    by_contra hn
    exact hz (subset_tsupport φ.val hn)
  simp only [hzero, zero_mul]

/-- Actual quotient pairing unfolds for every L² vector, including full-resolvent solutions. -/
theorem inner_value (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (φ : SmoothSeed) :
    inner ℂ f (value (character χ) (norm_character χ) φ) =
      ∫ z : UpperHalfPlane, φ.val z * conj (representative χ f z) := by
  have hu := weighted_unfold_of_integrable (character χ) (norm_character χ) φ.val
    (representative χ f) (representative_automorphic χ f) (seed_pair_integrable χ f φ)
  rw [L2.inner_def]
  calc
    _ = ∫ z in gamma0Domain q, wseries (character χ) φ.val z * conj (representative χ f z) := by
      apply integral_congr_ae
      filter_upwards [representative_ae_domain χ f,
        (wseries_memLp (character χ) (norm_character χ) φ.property.1
          φ.property.2.continuous).coeFn_toLp] with z hf hφ
      change inner ℂ (f z) (value (character χ) (norm_character χ) φ z) = _
      change value (character χ) (norm_character χ) φ z = _ at hφ
      rw [RCLike.inner_apply, hφ, hf]
    _ = _ := hu.2

end DirichletWeylBound.OriginalL2Unfolding
