module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Tactic.Group

/-!
# Abstract Ellers–Gordeev reduction

`commutatorSet_eq_univ_of_gauss_regular`: if `U * V` meets every conjugacy class and a single `h` has
`x * h ~ h` for `x ∈ U` and `h⁻¹ * z ~ h⁻¹` for `z ∈ V`, every element of `G` is a commutator.
-/

public section

namespace CFSG.LeanEval.Ore


/-- Ellers–Gordeev step, abstractly: if every element is conjugate to some `x * z` with `x ∈ U`,
`z ∈ V`, and there is `h` with `x * h ~ h` for all `x ∈ U` and `h⁻¹ * z ~ h⁻¹` for all `z ∈ V`,
then every element is a commutator. -/
theorem commutatorSet_eq_univ_of_gauss_regular {G : Type*} [Group G] (U V : Subgroup G) (h : G)
    (hU : ∀ x ∈ U, IsConj (x * h) h) (hV : ∀ z ∈ V, IsConj (h⁻¹ * z) h⁻¹)
    (hG : ∀ g : G, ∃ x ∈ U, ∃ z ∈ V, IsConj g (x * z)) :
    commutatorSet G = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨x, hx, z, hz, hgc⟩ := hG g
  obtain ⟨c, hc⟩ := isConj_iff.1 (hU x hx)
  obtain ⟨d, hd⟩ := isConj_iff.1 (hV z hz)
  obtain ⟨k, hk⟩ := isConj_iff.1 hgc
  have hxz : x * z = (x * h) * (h⁻¹ * z) := by simp [mul_assoc]
  generalize x * h = a at hxz hc
  generalize h⁻¹ * z = b at hxz hd
  have hh : h = c * a * c⁻¹ := hc.symm
  have hb : b = (d⁻¹ * c) * a⁻¹ * (d⁻¹ * c)⁻¹ := by
    have : b = d⁻¹ * h⁻¹ * d := by rw [← hd]; group
    rw [this, hh]; group
  have hk' : g = k⁻¹ * (a * (d⁻¹ * c) * a⁻¹ * (d⁻¹ * c)⁻¹) * k := by
    have : g = k⁻¹ * (x * z) * k := by rw [← hk]; group
    rw [this, hxz, hb]; group
  rw [mem_commutatorSet_iff]
  refine ⟨k⁻¹ * a * k, k⁻¹ * (d⁻¹ * c) * k, ?_⟩
  rw [commutatorElement_def, hk']; group

end CFSG.LeanEval.Ore
