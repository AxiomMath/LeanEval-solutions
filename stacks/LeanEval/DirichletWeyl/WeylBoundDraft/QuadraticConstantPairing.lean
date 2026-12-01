module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticConstantVector
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareDomainL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticConstantPairing
open Complex MeasureTheory Set HyperbolicQuotient CompactQuotientL2 PoincareUnfolding
open QuadraticConstantVector
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- The literal hyperbolic constant moment. -/
def moment (φ : ℝ → ℂ) : ℂ := ∫ y in Ioi (0:ℝ), φ y/(y:ℂ)^2

lemma constant_automorphic (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) :
    IsAutomorphic χ (fun _ => (1:ℂ)) := by
  intro g z
  rw [nebentypus_one χ hχ,one_mul]

/-- The actual constant vector pairs with P0(phi) by the original exact unfolding measure. -/
theorem inner_poincare (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a)
    (hs : Function.support φ ⊆ Icc a b) :
    inner ℂ (oneVector q) (PoincareDomainL2.value χ 0 φ hφ ha hs)=moment φ := by
  rw [L2.inner_def]
  calc
    _ = ∫ z in gamma0Domain q, PoincareSeries.series χ 0 φ z*conj (1:ℂ) := by
      apply integral_congr_ae
      filter_upwards [oneVector_ae q,PoincareDomainL2.value_ae χ 0 φ hφ ha hs] with z he hp
      rw [RCLike.inner_apply,he,hp]
    _ = ∫y in Ioi (0:ℝ),∫x : ℝ in 0..1,coordinateSeedPair 0 φ (fun _ => 1) x y :=
      poincare_unfold_coordinates χ 0 φ (fun _ => 1) (constant_automorphic χ hχ)
        (seedPair_integrable_cuspStrip 0 φ (fun _ => 1) hφ continuous_const ha hs)
    _ = moment φ := by
      simp [coordinateSeedPair,moment]

end DirichletWeylBound.QuadraticConstantPairing
