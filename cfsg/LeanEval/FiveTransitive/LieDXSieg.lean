module

public import LeanEval.FiveTransitive.SiegelAlg
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.NoncommRing

public section

/-! Siegel transformations as linear automorphisms of an abstract quadratic space, and the Steinberg
commutator relation. -/

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open QuadraticMap
open scoped commutatorElement

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

/-- The isometry group of `Q`. -/
@[expose] def isoQ : Subgroup (V ≃ₗ[K] V) where
  carrier := {A | ∀ x, Q (A x) = Q x}
  one_mem' := fun x => rfl
  mul_mem' := fun {A B} hA hB x => by
    show Q (A (B x)) = Q x
    rw [hA, hB]
  inv_mem' := fun {A} hA x => by
    have := hA (A⁻¹ x)
    rw [show A (A⁻¹ x) = x from by simp] at this
    exact this.symm

variable {Q}

/-- The Siegel transformation `T_{u,v} = 1 + N_{u,v}`. -/
@[expose] noncomputable def TS {u v : V} (h : Sing Q u v) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinear (LinearMap.id + nl Q u v) (LinearMap.id - nl Q u v)
    (by
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        map_sub, h.nl_nl]
      abel)
    (by
      apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
        map_add, h.nl_nl]
      abel)

theorem TS_apply {u v : V} (h : Sing Q u v) (x : V) : TS h x = x + nl Q u v x := rfl

theorem TS_symm_apply {u v : V} (h : Sing Q u v) (x : V) : (TS h).symm x = x - nl Q u v x := rfl

theorem TS_mem_isoQ {u v : V} (h : Sing Q u v) : TS h ∈ isoQ Q := fun x => by
  rw [TS_apply]; exact h.q_add_nl x

theorem TS_inv {u v : V} (h : Sing Q u v) (x : V) : (TS h)⁻¹ x = x - nl Q u v x := rfl

/-- Steinberg commutator relation for `TS`. -/
theorem comm_TS {a b c d : V} (h1 : Sing Q a c) (h2 : Sing Q d b) (hab : Sing Q a b)
    (had : polar Q a d = 0) (hbc : polar Q b c = 0) (hcd : polar Q c d = 1) :
    ⁅TS h1, TS h2⁆ = TS hab := by
  apply LinearEquiv.ext
  intro x
  rw [commutatorElement_def]
  simp only [LinearEquiv.mul_apply, TS_inv, TS_apply]
  have := steinberg a b c d h1.qu hab.qv h1.qv h2.qu hab.uv h1.uv had hbc h2.vu hcd x
  exact this

theorem TS_mem_commutator {a b c d : V} (h1 : Sing Q a c) (h2 : Sing Q d b) (hab : Sing Q a b)
    (had : polar Q a d = 0) (hbc : polar Q b c = 0) (hcd : polar Q c d = 1) :
    TS hab ∈ ⁅isoQ Q, isoQ Q⁆ := by
  rw [← comm_TS h1 h2 hab had hbc hcd]
  exact Subgroup.commutator_mem_commutator (TS_mem_isoQ h1) (TS_mem_isoQ h2)

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
