module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
Determinant obstruction: if `f - 1` has image `S` of dimension 2 and `f` has eigenvalues `-1` and `1` on `S`,
then `det f = -1`.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Module

universe u v

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

theorem det_eq_neg_one_of [FiniteDimensional F V] (h2 : (2 : F) ≠ 0) (f : V →ₗ[F] V)
    (S : Submodule F V) (hS : ∀ x, f x - x ∈ S) (hdim : finrank F S = 2) (z e : V)
    (hzS : z ∈ S) (heS : e ∈ S) (hz : f z = -z) (he : f e = e) (hz0 : z ≠ 0) (he0 : e ≠ 0) :
    LinearMap.det f = -1 := by
  have hSf : S ≤ S.comap f := by
    intro x hx
    have := S.add_mem (hS x) hx
    simpa using this
  have hq : S.mapQ S f hSf = LinearMap.id := by
    apply LinearMap.ext
    intro v
    induction v using Submodule.Quotient.induction_on with
    | _ v => exact (Submodule.Quotient.eq S).mpr (by simpa using hS v)
  have hdet : LinearMap.det f = LinearMap.det (f.restrict hSf) := by
    rw [LinearMap.det_eq_det_mul_det S f hSf, hq, LinearMap.det_id, mul_one]
  rw [hdet]
  -- basis of `S`
  let z' : S := ⟨z, hzS⟩
  let e' : S := ⟨e, heS⟩
  have hli : LinearIndependent F ![z', e'] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : s • z + t • e = 0 := by
      have := congrArg Subtype.val hst
      simpa [z', e'] using this
    have h3 : (f (s • z + t • e)) = 0 := by rw [h1]; simp
    rw [map_add, map_smul, map_smul, hz, he] at h3
    have h4 : ((2 : F) * t) • e = 0 := by
      have : ((2 : F) * t) • e = (s • z + t • e) + (s • -z + t • e) := by module
      rw [this, h1, h3, add_zero]
    have ht : t = 0 := by
      rcases smul_eq_zero.1 h4 with h | h
      · exact (mul_eq_zero.1 h).resolve_left h2
      · exact absurd h he0
    subst ht
    simp only [zero_smul, add_zero] at h1
    exact ⟨(smul_eq_zero.1 h1).resolve_right hz0, rfl⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = z' := by simp [b]
  have hb1 : b 1 = e' := by simp [b]
  have hg0 : f.restrict hSf z' = -z' := Subtype.ext (by simp [z', hz])
  have hg1 : f.restrict hSf e' = e' := Subtype.ext (by simp [e', he])
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hg0' : f.restrict hSf (b 0) = -(b 0) := by rw [hb0]; exact hg0
  have hg1' : f.restrict hSf (b 1) = b 1 := by rw [hb1]; exact hg1
  simp [LinearMap.toMatrix_apply, hg0', hg1', Finsupp.single_apply]

end CFSG.LeanEval.Ore.F3
