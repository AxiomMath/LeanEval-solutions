module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.One3

/-!
# `m = 1`: stabiliser elements as products of reflections in `O(qs 1)`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalInvolution
open CFSG.LeanEval.Ore.OmegaMinus.Base
open scoped commutatorElement

variable {K : Type} [Field K] [Finite K] {b c : K} [Fact (Irreducible (fp b c))]

/-- the reflection in `wvec ω` as an element of `O(qs 1)` -/
@[expose] noncomputable def rf (b c : K) [Fact (Irreducible (fp b c))] (ω : F b c) (hω : ω ≠ 0) :
    orthogonalGroup (qs 1 K b c) :=
  letI : Invertible (qs 1 K b c (wvec b c ω)) := invertibleOfNonzero (wvec_ne hω)
  reflectionOrthogonal (qs 1 K b c) (wvec b c ω)

theorem rf_apply (ω : F b c) (hω : ω ≠ 0) (v : Idx 1 → K) :
    ((rf b c ω hω : orthogonalGroup (qs 1 K b c)) : (Idx 1 → K) ≃ₗ[K] (Idx 1 → K)) v =
      reflect (qs 1 K b c) (wvec b c ω) v := by
  letI : Invertible (qs 1 K b c (wvec b c ω)) := invertibleOfNonzero (wvec_ne hω)
  unfold rf
  rw [coe_reflectionOrthogonal, ← reflect_eq_reflection]

theorem toLin_stab_true {s : Matrix.GeneralLinearGroup (Idx 1) K} {θ ω : F b c} (hω : ω ≠ 0)
    (hθ : θ = -(ω / sg b c ω)) (hform : IsStabForm b c (s : Matrix (Idx 1) (Idx 1) K) θ true)
    (hN : θ * sg b c θ = 1) :
    toLinEquiv (Idx 1) K s = ((rf b c ω hω : orthogonalGroup (qs 1 K b c)) : (Idx 1 → K) ≃ₗ[K] (Idx 1 → K)) :=
  LinearEquiv.ext fun v => by
    rw [toLinEquiv_apply, rf_apply, stab_true_eq_reflect hω hθ hform hN]

theorem toLin_stab_false {s : Matrix.GeneralLinearGroup (Idx 1) K} {θ ω : F b c} (hω : ω ≠ 0)
    (hθ : θ = ω / sg b c ω) (hform : IsStabForm b c (s : Matrix (Idx 1) (Idx 1) K) θ false) :
    toLinEquiv (Idx 1) K s = ((rf b c ω hω * rf b c 1 one_ne_zero : orthogonalGroup (qs 1 K b c)) :
      (Idx 1 → K) ≃ₗ[K] (Idx 1 → K)) :=
  LinearEquiv.ext fun v => by
    rw [toLinEquiv_apply]
    simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, rf_apply]
    apply Phi_inj b c
    rw [hform v, Mfun_false, Phi_eq b c (reflect (qs 1 K b c) (wvec b c ω) _),
      Wv_reflect ω hω, (reflect_xy ω hω _).1, (reflect_xy ω hω _).2,
      (reflect_xy 1 one_ne_zero v).1, (reflect_xy 1 one_ne_zero v).2, Wv_reflect 1 one_ne_zero,
      Phi_eq b c v]
    have hsω : sg b c ω ≠ 0 := fun h => hω (sg_eq_zero b c h)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hθ, sg_sg] <;> field_simp

end CFSG.LeanEval.Ore.OmegaMinus
