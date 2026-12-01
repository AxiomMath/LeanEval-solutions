module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Tactic.Group

/-!
# Ellers–Gordeev criterion (abstract)

If every element of `G` is conjugate into `U · V` and a single `h` makes every element of `U` of the
form `x⁻¹ h x h⁻¹` and every element of `V` of the form `h z h⁻¹ z⁻¹`, then every element is a
commutator.  Identity used: `x⁻¹ [h, x z] x = (x⁻¹ h x h⁻¹)(h z h⁻¹ z⁻¹)`.
-/

public section

namespace CFSG.LeanEval.Ore

/-- Data for the Ellers–Gordeev argument: sets `U`, `V` (positive/negative unipotent radicals)
and a torus element `h`. -/
structure GaussData (G : Type*) [Group G] where
  U : Set G
  V : Set G
  h : G
  /-- every element is conjugate into `U · V` (Gauss/Bruhat step) -/
  gauss : ∀ g : G, ∃ c u v, u ∈ U ∧ v ∈ V ∧ c * g * c⁻¹ = u * v
  /-- `h` is regular on `U` -/
  regU : ∀ u ∈ U, ∃ x, u = x⁻¹ * h * x * h⁻¹
  /-- `h` is regular on `V` -/
  regV : ∀ v ∈ V, ∃ z, v = h * z * h⁻¹ * z⁻¹

theorem GaussData.commutatorSet_eq_univ {G : Type*} [Group G] (D : GaussData G) :
    commutatorSet G = Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨c, u, v, hu, hv, hc⟩ := D.gauss g
  obtain ⟨x, rfl⟩ := D.regU u hu
  obtain ⟨z, rfl⟩ := D.regV v hv
  have key : c * g * c⁻¹ = x⁻¹ * (D.h * (x * z) * D.h⁻¹ * (x * z)⁻¹) * x := by
    rw [hc]; group
  have hg : g = c⁻¹ * (x⁻¹ * (D.h * (x * z) * D.h⁻¹ * (x * z)⁻¹) * x) * c := by
    rw [← key]; group
  rw [mem_commutatorSet_iff]
  refine ⟨c⁻¹ * x⁻¹ * D.h * x * c, c⁻¹ * z * x * c, ?_⟩
  rw [hg, commutatorElement_def]; group

end CFSG.LeanEval.Ore
