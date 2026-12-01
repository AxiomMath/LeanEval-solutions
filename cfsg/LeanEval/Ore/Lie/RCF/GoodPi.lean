module

public import LeanEval.Ore.Lie.RCF.Good
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Rational canonical form: products

`good_pi`: `Good` is preserved by finite products.
-/

public section

universe u v

namespace CFSG.LeanEval.Ore.RCF

open Matrix

variable {K : Type*} [Field K]

@[expose] def PiStmt (ι : Type u) [Fintype ι] : Prop :=
  ∀ (N : ι → Type v) [∀ i, AddCommGroup (N i)]
    [∀ i, Module K (N i)] (g : ∀ i, N i →ₗ[K] N i), (∀ i, Good (g i)) →
    Good (LinearMap.pi fun i => g i ∘ₗ LinearMap.proj i)

theorem good_pi (ι : Type u) [Fintype ι] : PiStmt.{u, v} (K := K) ι := by
  refine Fintype.induction_empty_option (P := fun ι _ => PiStmt.{u, v} (K := K) ι) ?_ ?_ ?_ ι
  · intro α β _ e ih N _ _ g h
    have h0 := ih (fun a => N (e a)) (fun a => g (e a)) (fun a => h _)
    have key : ∀ (y : (i' : α) → N (e i')) (a : α), (LinearEquiv.piCongrLeft K N e y) (e a) = y a :=
      fun y a => Equiv.piCongrLeft_apply_apply (P := N) e y a
    refine h0.congr (LinearEquiv.piCongrLeft K N e) (fun x => ?_)
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [key]
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, key]
  · intro N _ _ g h
    exact good_of_subsingleton _
  · intro α _ ih N _ _ g h
    have h0 := (h none).prod (ih (fun a => N (some a)) (fun a => g (some a)) (fun a => h _))
    refine h0.congr (LinearEquiv.piOptionEquivProd K (M := N)).symm (fun x => ?_)
    ext a
    cases a <;> rfl

end CFSG.LeanEval.Ore.RCF
