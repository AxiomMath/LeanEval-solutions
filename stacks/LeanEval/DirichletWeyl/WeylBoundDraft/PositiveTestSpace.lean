module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPositiveTest
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveTestSpace
open Set MeasureTheory CompactPositiveTest
open scoped ContDiff

/-- The actual real vector space of smooth compact positive-height tests. -/
@[expose] def space : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Good f}
  zero_mem' := by
    change Good (fun _ : ℝ => (0:ℝ))
    exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    intro f g hf hg
    change Good f at hf
    change Good g at hg
    change Good (f+g)
    exact ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' := by
    intro c f hf
    change Good f at hf
    change Good (c • f)
    exact ⟨hf.1.const_smul c, hf.2.1.smul_left,
      (tsupport_smul_subset_right (f := fun _ : ℝ => c) (g := f)).trans hf.2.2⟩

/-- Every genuine locally integrable function pairs integrably with these actual tests. -/
theorem integrable_pair {m : ℝ → ℂ} (hm : LocallyIntegrableOn m (Ioi 0))
    {φ : ℝ → ℝ} (hφ : Good φ) : Integrable (fun x => φ x • m x) := by
  let K := tsupport φ
  have hi : Integrable (K.indicator m) :=
    (integrable_indicator_iff hφ.2.1.measurableSet).mpr
      (hm.integrableOn_compact_subset hφ.2.2 hφ.2.1)
  have h := hi.smul_of_top_right
    (hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2.1 volume)
  convert h using 1
  ext x
  by_cases hx : x ∈ K
  · simp [hx]
  · simp [hx, show φ x = 0 from image_eq_zero_of_notMem_tsupport hx]

/-- Pairing with the literal locally integrable mean is real linear on compact tests. -/
@[expose] def pairing (m : ℝ → ℂ) (hm : LocallyIntegrableOn m (Ioi 0)) : space →ₗ[ℝ] ℂ where
  toFun φ := ∫ x, φ.1 x • m x
  map_add' φ ψ := by
    change (∫ x, (φ.1 x + ψ.1 x) • m x) = _
    simp_rw [add_smul]
    exact integral_add (integrable_pair hm φ.2) (integrable_pair hm ψ.2)
  map_smul' c φ := by
    change (∫ x, (c * φ.1 x) • m x) = c • ∫ x, φ.1 x • m x
    simp_rw [mul_smul]
    exact integral_smul c _

/-- The two exact Euler obstruction moments form a real linear map. -/
@[expose] def moments : space →ₗ[ℝ] (ℝ × ℝ) where
  toFun φ := (∫ x, x^3 * φ.1 x, ∫ x, φ.1 x / x^2)
  map_add' φ ψ := by
    apply Prod.ext
    · change (∫ x, x^3 * (φ.1 x + ψ.1 x)) = _
      simp_rw [mul_add]
      exact integral_add
        ((pow_mul_good φ.2 3).1.continuous.integrable_of_hasCompactSupport (pow_mul_good φ.2 3).2.1)
        ((pow_mul_good ψ.2 3).1.continuous.integrable_of_hasCompactSupport (pow_mul_good ψ.2 3).2.1)
    · change (∫ x, (φ.1 x + ψ.1 x) / x^2) = _
      simp_rw [add_div]
      exact integral_add
        ((div_pow_good φ.2 2).1.continuous.integrable_of_hasCompactSupport (div_pow_good φ.2 2).2.1)
        ((div_pow_good ψ.2 2).1.continuous.integrable_of_hasCompactSupport (div_pow_good ψ.2 2).2.1)
  map_smul' c φ := by
    apply Prod.ext
    · change (∫ x, x^3 * (c * φ.1 x)) = c * ∫ x, x^3 * φ.1 x
      simp_rw [show ∀ x : ℝ, x^3 * (c * φ.1 x) = c * (x^3 * φ.1 x) from fun x => by ring]
      exact integral_const_mul c _
    · change (∫ x, (c * φ.1 x) / x^2) = c * ∫ x, φ.1 x / x^2
      simp_rw [mul_div_assoc]
      exact integral_const_mul c _

end DirichletWeylBound.PositiveTestSpace
