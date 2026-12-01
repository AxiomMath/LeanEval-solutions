module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Jordan.Rep
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Jordan's theorem: the unitary trick

A finite group with a faithful representation on `V` preserving a positive definite Hermitian
form `B` embeds into the unitary group of `(V, B)`; we deduce Jordan's theorem for finite
subgroups of `GL_d(ℂ)` by averaging the standard form.

Blueprint node: T1, input `Jordan` (`BLUEPRINT.md`, section "NS and the T1 overlay"); used by `Quasirandom.lean`.

Reference: C. Jordan, *Mémoire sur les équations différentielles linéaires à intégrale algébrique*, J. reine angew. Math. 84 (1878); Curtis–Reiner, *Representation theory of finite groups and associative algebras*, §36; our own development, no external source copied.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.Jordan

open scoped ComplexConjugate

/-- Jordan's theorem for a finite group with a faithful representation preserving a positive
definite Hermitian form. -/
theorem exists_abelian_normal_index_le_form (d : ℕ) :
    ∃ J : ℕ, 0 < J ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = d → ∀ (B : V → V → ℂ),
      (∀ x y, conj (B y x) = B x y) → (∀ x, 0 ≤ (B x x).re) →
      (∀ x y z, B (x + y) z = B x z + B y z) → (∀ x y (r : ℂ), B (r • x) y = conj r * B x y) →
      (∀ x, B x x = 0 → x = 0) →
      ∀ (G : Type) [Group G] [Finite G] (ρ : G →* (V ≃ₗ[ℂ] V)), Function.Injective ρ →
      (∀ g x y, B (ρ g x) (ρ g y) = B x y) →
        ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ J := by
  obtain ⟨J, hJ, h⟩ := exists_abelian_normal_index_le_rep d
  refine ⟨J, hJ, fun V _ _ _ hd B h1 h2 h3 h4 h5 G _ _ ρ hρ hinv => ?_⟩
  letI : Inner ℂ V := ⟨B⟩
  let c : InnerProductSpace.Core ℂ V :=
    { toInner := inferInstance
      conj_inner_symm := h1
      re_inner_nonneg := h2
      add_left := h3
      smul_left := h4
      definite := h5 }
  letI : NormedAddCommGroup V := @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ c
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  let ρ' : G →* (V ≃ₗᵢ[ℂ] V) :=
    { toFun := fun g => (ρ g).isometryOfInner (hinv g)
      map_one' := by ext; simp
      map_mul' := fun g g' => by ext; simp }
  refine h V hd G ρ' fun g g' hgg => ?_
  apply hρ
  ext x
  exact congrArg (fun f : V ≃ₗᵢ[ℂ] V => f x) hgg

end NikolovSegal.KeyThm.T1.Jordan
