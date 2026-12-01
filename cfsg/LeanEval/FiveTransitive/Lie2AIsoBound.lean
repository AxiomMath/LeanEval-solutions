module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

/-- A totally isotropic subgroup of a nondegenerate reflexive biadditive form on a finite
`F_p`-vector space has `|S|² ≤ |V|`. -/
theorem iso_card_bound {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] (β : V →+ V →+ ZMod p) (hnd : ∀ v, (∀ w, β v w = 0) → v = 0)
    (hrefl : ∀ v w, β v w = 0 → β w v = 0) (S : AddSubgroup V)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, β s s' = 0) : Nat.card S * Nat.card S ≤ Nat.card V := by
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let B : LinearMap.BilinForm (ZMod p) V :=
    AddMonoidHom.toZModLinearMap p
      (AddMonoidHom.mk' (fun v => AddMonoidHom.toZModLinearMap p (β v)) (by
        intro a b; ext w; simp))
  have hB : ∀ v w, B v w = β v w := fun v w => rfl
  have hnd' : B.Nondegenerate := by
    refine ⟨fun v hv => hnd v (fun w => hv w), fun w hw => hnd w (fun v => hrefl v w (hw v))⟩
  let Sm : Submodule (ZMod p) V := AddSubgroup.toZModSubmodule p S
  have hle : Sm ≤ B.orthogonal Sm := by
    intro x hx y hy
    exact hS y hy x hx
  have h1 := Submodule.finrank_mono hle
  have h4 := LinearMap.BilinForm.finrank_orthogonal (K := ZMod p) (V := V) (B := B) hnd' Sm
  have h2 : Nat.card S = p ^ Module.finrank (ZMod p) Sm := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Sm)
    rw [Nat.card_zmod] at h
    rw [← h]
    exact Nat.card_congr (Equiv.refl _)
  have h3 : Nat.card V = p ^ Module.finrank (ZMod p) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [h2, h3, ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

end CFSG.Applications.LeanEval.FiveTransitive
