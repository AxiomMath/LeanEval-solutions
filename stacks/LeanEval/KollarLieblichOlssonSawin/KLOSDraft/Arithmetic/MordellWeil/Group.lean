module

public import Mathlib.RingTheory.RegularLocalRing.Defs

set_option maxSynthPendingDepth 3

/-!
# Group-theoretic reductions for the Mordell–Weil node (N2b)

Elementary facts about finitely generated abelian groups used in the reduction of
`pic_fg_of_curve` to the Mordell–Weil–Lang–Néron theorem for Jacobians
(`blueprint/B-mordellWeil.md`, Part 0).
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil

/-- A subgroup of a finitely generated abelian group is finitely generated. -/
theorem fg_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H)
    (hφ : Function.Injective φ) (hH : AddGroup.FG H) : AddGroup.FG G := by
  haveI : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.mpr hH
  haveI : Module.Finite ℤ G := Module.Finite.of_injective φ.toIntLinearMap hφ
  exact Module.Finite.iff_addGroup_fg.mp inferInstance

/-- A group with a homomorphism to `ℤ` whose kernel is finitely generated is finitely generated
(the degree reduction `Pic(C)` vs `Pic⁰(C)`). -/
theorem fg_of_degree_ker {G : Type*} [AddCommGroup G] (φ : G →+ ℤ) (h : AddGroup.FG φ.ker) :
    AddGroup.FG G := by
  haveI : Module.Finite ℤ φ.ker := Module.Finite.iff_addGroup_fg.mpr h
  let N : Submodule ℤ G := φ.ker.toIntSubmodule
  haveI : Module.Finite ℤ N := inferInstanceAs (Module.Finite ℤ φ.ker)
  haveI : Module.Finite ℤ (G ⧸ N) := by
    let ψ : G ⧸ N →ₗ[ℤ] ℤ := N.liftQ φ.toIntLinearMap (fun x hx => hx)
    have hinj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot']
      · rfl
    haveI : Module.Finite ℤ (LinearMap.range ψ) := inferInstance
    exact Module.Finite.of_injective ψ hinj
  haveI : Module.Finite ℤ G := Module.Finite.of_submodule_quotient N
  exact Module.Finite.iff_addGroup_fg.mp inferInstance

end KLOS.MordellWeil

end
