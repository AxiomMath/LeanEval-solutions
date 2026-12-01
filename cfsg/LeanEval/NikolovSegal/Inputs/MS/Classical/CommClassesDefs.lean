module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Definitions for the orbit count of commutants of semisimple matrix sets

See `CommClasses.lean`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses

open Matrix Module

variable {n : ℕ} {K : Type} [Field K]

/-- A submodule is stable under all matrices of `S`. -/
def StableUnder (S : Set (Matrix (Fin n) (Fin n) K)) (W : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ S, ∀ v ∈ W, x.mulVec v ∈ W

/-- `K^n` is a semisimple module for the matrices in `S`. -/
def SemisimpleSet (S : Set (Matrix (Fin n) (Fin n) K)) : Prop :=
  ∀ W : Submodule K (Fin n → K), StableUnder S W →
    ∃ W' : Submodule K (Fin n → K), StableUnder S W' ∧ IsCompl W W'

/-- `T` is a minimal nonzero `S`-stable subspace (a simple module). -/
def IsSimpleStable (S : Set (Matrix (Fin n) (Fin n) K)) (T : Submodule K (Fin n → K)) : Prop :=
  StableUnder S T ∧ T ≠ ⊥ ∧ ∀ T' : Submodule K (Fin n → K), T' ≤ T → StableUnder S T' → T' = ⊥
      ∨ T' = T

/-- The `K`-space of `S`-equivariant `K`-linear maps `T → K^n` with image in `W`. -/
def homSpace (S : Set (Matrix (Fin n) (Fin n) K)) (T W : Submodule K (Fin n → K)) :
    Submodule K (T →ₗ[K] (Fin n → K)) where
  carrier := {f | (∀ x ∈ S, ∀ t : T, ∀ h : x.mulVec t.1 ∈ T, f ⟨x.mulVec t.1, h⟩ = x.mulVec (f t)) ∧
    ∀ t, f t ∈ W}
  zero_mem' := ⟨fun x _ t h => by simp [Matrix.mulVec_zero], fun t => W.zero_mem⟩
  add_mem' {f g} hf hg := ⟨fun x hx t h => by
      simp [hf.1 x hx t h, hg.1 x hx t h, Matrix.mulVec_add],
    fun t => W.add_mem (hf.2 t) (hg.2 t)⟩
  smul_mem' c f hf := ⟨fun x hx t h => by simp [hf.1 x hx t h, Matrix.mulVec_smul],
    fun t => W.smul_mem c (hf.2 t)⟩

/-- Isomorphism of `S`-modules between stable subspaces. -/
def SIso (S : Set (Matrix (Fin n) (Fin n) K)) (T T' : Submodule K (Fin n → K)) : Prop :=
  ∃ f ∈ homSpace S T T', Function.Injective f ∧ LinearMap.range f = T'

/-- The data triple of a simple `S`-module `T ≤ K^n`: `(dim T, dim End T, μ)` with
`μ = dim Hom(T, K^n) / dim End T`. -/
noncomputable def tripleOf (S : Set (Matrix (Fin n) (Fin n) K)) (T : Submodule K (Fin n → K)) :
    ℕ × ℕ × ℕ :=
  (Module.finrank K T, Module.finrank K (homSpace S T T),
    Module.finrank K (homSpace S T ⊤) / Module.finrank K (homSpace S T T))

/-- The simple-module data of `S`: number of isomorphism classes of simple submodules with a given
triple. -/
noncomputable def simpleData (S : Set (Matrix (Fin n) (Fin n) K)) : ℕ × ℕ × ℕ → ℕ :=
  fun t => Nat.card {C : Set (Submodule K (Fin n → K)) // ∃ T, IsSimpleStable S T ∧
    tripleOf S T = t ∧ C = {T' | IsSimpleStable S T' ∧ SIso S T T'}}

/-- Admissible data: finitely many nonzero entries, all with `d, e, μ > 0` and `e ∣ d`, and
`Σ d μ f(d,e,μ) = n`. -/
def dataSet (n : ℕ) : Set (ℕ × ℕ × ℕ → ℕ) :=
  {f | ∃ s : Finset (ℕ × ℕ × ℕ), (∀ t, f t ≠ 0 → t ∈ s) ∧
    (∀ t ∈ s, 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.1 ∣ t.1) ∧
    ∑ t ∈ s, t.1 * t.2.2 * f t = n}

