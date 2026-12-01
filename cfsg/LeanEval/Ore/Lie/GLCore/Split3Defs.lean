module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Abstract set-up for `split_three` (q = 3, d = 2), N ≥ 6

Coordinate-free statement of the biorthogonal data of `splitData_of_biorth` (see `SPLIT3_PROOF.md`).

* `Adm A c0 r0 x ℓ`: `x = (x₁,x₂)`, `ℓ = (ℓ₁,ℓ₂)` satisfy (B1)–(B7), where (B7) is formulated as
  `rank (A − ε + ε P) ≥ 4` (`P v = ∑ ℓᵢ(v) xᵢ`), equivalent to `rank (S − ε) ≥ 2`
  (`rank_schur_sub_add` in `SplitCommon.lean`).
* `WGood A c0 r0 x`: the conditions on `x` alone used by the Lm-stage.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `A - ε`. -/
abbrev shf (A : V →ₗ[K] V) (ε : K) : V →ₗ[K] V := A - ε • LinearMap.id

/-- `W = ⟨x₁, x₂⟩`. -/
@[expose] def Wsp (x : Fin 2 → V) : Submodule K V := Submodule.span K (Set.range x)

/-- `T W` with `T = A - 1`. -/
@[expose] def Tsp (A : V →ₗ[K] V) (x : Fin 2 → V) : Submodule K V := (Wsp x).map (shf A 1)

/-- `Y = W + T W`. -/
@[expose] def Ysp (A : V →ₗ[K] V) (x : Fin 2 → V) : Submodule K V := Wsp x ⊔ Tsp A x

/-- `G_ε = {v | (A - ε) v ∈ A W}`. -/
@[expose] def Gsp (A : V →ₗ[K] V) (ε : K) (x : Fin 2 → V) : Submodule K V :=
  ((Wsp x).map A).comap (shf A ε)

/-- `V' = ker ℓ₁ ⊓ ker ℓ₂`. -/
@[expose] def Vp (ℓ : Fin 2 → Module.Dual K V) : Submodule K V := ⨅ i, LinearMap.ker (ℓ i)

/-- `P v = ∑ ℓᵢ(v) xᵢ`. -/
@[expose] def Pm (x : Fin 2 → V) (ℓ : Fin 2 → Module.Dual K V) : V →ₗ[K] V := ∑ i, (ℓ i).smulRight (x i)

/-- (B1)–(B7) for the biorthogonal data `(x, ℓ)`. -/
structure Adm [FiniteDimensional K V] (A : V →ₗ[K] V) (c0 : V) (r0 : Module.Dual K V)
    (x : Fin 2 → V) (ℓ : Fin 2 → Module.Dual K V) : Prop where
  b1 : ∀ i j, ℓ i (x j) = if i = j then 1 else 0
  b2 : ∀ i j, ℓ i (shf A 1 (x j)) = 0
  b3 : ∃ j, shf A 1 (x j) ≠ 0
  b4 : ∃ i v, ℓ i (shf A 1 v) ≠ 0
  b5 : ∃ i, ℓ i c0 ≠ 0
  b6 : ∃ j, r0 (x j) ≠ 0
  b7 : ∀ ε : K, (ε = 1 ∨ ε = -1) →
    finrank K (LinearMap.ker (shf A ε + ε • Pm x ℓ)) + 4 ≤ finrank K V

/-- Conditions on `W = ⟨x₁,x₂⟩` (see `SPLIT3_PROOF.md` §2, hypotheses (H0)–(H3)). -/
structure WGood [FiniteDimensional K V] (A : V ≃ₗ[K] V) (c0 : V) (r0 : Module.Dual K V)
    (x : Fin 2 → V) : Prop where
  indep : LinearIndependent K x
  /-- (V2): `w ∈ W, T w ∈ W ⇒ T w = 0`. -/
  v2 : ∀ w ∈ Wsp (K := K) x, shf (A : V →ₗ[K] V) 1 w ∈ Wsp (K := K) x → shf (A : V →ₗ[K] V) 1 w = 0
  b3 : ∃ j, shf (A : V →ₗ[K] V) 1 (x j) ≠ 0
  b6 : ∃ j, r0 (x j) ≠ 0
  /-- (H3): `c0 ∉ T W`. -/
  h3 : c0 ∉ Tsp (A : V →ₗ[K] V) x
  /-- (H1), `ρ_ε = 2`: `W ∩ R_ε = 0`. -/
  viab2 : ∀ ε : K, (ε = 1 ∨ ε = -1) →
    finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)) = 2 →
      Wsp x ⊓ LinearMap.range (shf (A : V →ₗ[K] V) ε) = ⊥
  /-- (H1), `ρ_ε = 3`: also `W ∩ R_ε = 0`. -/
  viab3 : ∀ ε : K, (ε = 1 ∨ ε = -1) →
    finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)) = 3 →
      Wsp x ⊓ LinearMap.range (shf (A : V →ₗ[K] V) ε) = ⊥
  /-- (H1), `ρ_ε = 4`. -/
  viab4 : ∀ ε : K, (ε = 1 ∨ ε = -1) →
    finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)) = 4 →
      ¬ Wsp x ≤ LinearMap.range (shf (A : V →ₗ[K] V) ε)
  /-- (H2): `ρ₊ = 2 ⇒ dim T W = 1`. -/
  h2 : finrank K (LinearMap.range (shf (A : V →ₗ[K] V) 1)) = 2 →
    finrank K (Tsp (A : V →ₗ[K] V) x) = 1

end CFSG.LeanEval.Ore.GLCore
