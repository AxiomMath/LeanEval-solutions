module

public import LeanEval.Ore.Lie.GLCore.Split3Defs
public import LeanEval.Ore.Lie.GLCore.Split3Count
public import Mathlib.Tactic.LinearCombination

/-!
# Fibres of the restriction map on `E = Y^⊥`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

instance instFiniteDual [Finite K] [FiniteDimensional K V] : Finite (Module.Dual K V) := by
  haveI : Module.Finite K (Module.Dual K V) := inferInstance
  exact Module.finite_of_finite K

/-- A fibre `{e ∈ Y^⊥ | ∀ u ∈ U, (ψ + e) u = h u}` has at most `|(Y ⊔ U)^⊥|` elements. -/
theorem card_fiber_le [Finite K] [FiniteDimensional K V] (Y U : Submodule K V)
    (ψ : Module.Dual K V) (h : V → K) :
    Nat.card {e : Y.dualAnnihilator // ∀ u ∈ U, (ψ + (e : Module.Dual K V)) u = h u} ≤
      Nat.card (Y ⊔ U).dualAnnihilator := by
  classical
  by_cases hne : Nonempty {e : Y.dualAnnihilator // ∀ u ∈ U, (ψ + (e : Module.Dual K V)) u = h u}
  · obtain ⟨⟨e0, he0⟩⟩ := hne
    refine Nat.card_le_card_of_injective
      (fun e => (⟨(e.1 : Module.Dual K V) - e0, ?_⟩ : (Y ⊔ U).dualAnnihilator)) ?_
    · rw [Submodule.mem_dualAnnihilator]
      intro y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
      have h1 := (Submodule.mem_dualAnnihilator _).mp e.1.2 a ha
      have h2 := (Submodule.mem_dualAnnihilator _).mp e0.2 a ha
      have h3 := e.2 b hb
      have h4 := he0 b hb
      simp only [LinearMap.add_apply] at h3 h4
      simp [h1, h2]
      linear_combination h3 - h4
    · intro e e' hee
      have := congrArg Subtype.val hee
      simp only [sub_left_inj] at this
      exact Subtype.ext (Subtype.ext this)
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem card_ann_mul [Finite K] [FiniteDimensional K V] (hq : Nat.card K = 3)
    (Y U : Submodule K V) :
    3 ^ (finrank K ↥(Y ⊔ U) - finrank K ↥Y) * Nat.card (Y ⊔ U).dualAnnihilator =
      Nat.card Y.dualAnnihilator := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (Y ⊔ U)
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq Y
  have h3 : finrank K ↥Y ≤ finrank K ↥(Y ⊔ U) := Submodule.finrank_mono le_sup_left
  rw [natCard_eq_pow_finrank (K := K) (V := ↥(Y ⊔ U).dualAnnihilator),
    natCard_eq_pow_finrank (K := K) (V := ↥Y.dualAnnihilator), hq, ← pow_add]
  congr 1
  omega

end CFSG.LeanEval.Ore.GLCore
