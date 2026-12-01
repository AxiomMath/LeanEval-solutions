module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.GoodXMax
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Cyclic endomorphisms (module level)

An endomorphism `T` of a finite-dimensional space with `aeval T f = 0`, `f` the minimal polynomial and
`deg f = dim V` has a cyclic vector `x` (annihilator exactly `(f)`, `K[T]x = V`), and two such `T, T'`
(with the same `f`) are conjugate by a linear equivalence.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Polynomial CFSG.LeanEval.Ore

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_cyclic_vec (T : Module.End K V) {f : K[X]} (hf0 : f ≠ 0)
    (hdeg : f.natDegree = Module.finrank K V) (hfT : aeval T f = 0)
    (hmin : ∀ g : K[X], aeval T g = 0 → f ∣ g) :
    ∃ x : V, (∀ P : K[X], aeval T P x = 0 → f ∣ P) ∧ ∀ y : V, ∃ P : K[X], aeval T P x = y := by
  obtain ⟨x, hx⟩ := exists_isExact_of_dvd T hf0 hfT hmin f dvd_rfl
  refine ⟨x, hx.2, ?_⟩
  set n := Module.finrank K V with hn
  let c : Fin n → V := fun k => (T ^ (k : ℕ)) x
  have hcoef : ∀ a : Fin n → K, aeval T (∑ k : Fin n, C (a k) * X ^ (k : ℕ)) x = ∑ k, a k • c k := by
    intro a
    simp [map_sum, c, Module.End.pow_apply, LinearMap.sum_apply, Polynomial.aeval_def, eval₂_C_X]
  have hLI : LinearIndependent K c := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    set g : K[X] := ∑ k : Fin n, C (a k) * X ^ (k : ℕ) with hg
    have hdvd : f ∣ g := hx.2 g (by rw [hcoef]; exact ha)
    have hgdeg : g.degree < f.degree := by
      rw [degree_eq_natDegree hf0, hdeg]
      exact degree_sum_fin_lt a
    have hg0 : g = 0 := eq_zero_of_dvd_of_degree_lt hdvd hgdeg
    intro i
    have := congrArg (fun p => p.coeff (i : ℕ)) hg0
    simpa [hg, coeff_C_mul, coeff_X_pow, Finset.sum_apply, finset_sum_coeff,
      Fin.val_inj] using this
  have hspan : Submodule.span K (Set.range c) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hLI, Fintype.card_fin]
  intro y
  have hy : y ∈ Submodule.span K (Set.range c) := by rw [hspan]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hy
  exact ⟨_, by rw [hcoef]; exact ha⟩


theorem exists_conj_cyclic (T T' : Module.End K V) {f : K[X]}
    (hfT : aeval T f = 0) (hfT' : aeval T' f = 0) {x x' : V}
    (hx : ∀ P : K[X], aeval T P x = 0 → f ∣ P) (hx' : ∀ P : K[X], aeval T' P x' = 0 → f ∣ P)
    (hs : ∀ y : V, ∃ P : K[X], aeval T P x = y) (hs' : ∀ y : V, ∃ P : K[X], aeval T' P x' = y) :
    ∃ g : V ≃ₗ[K] V, ∀ y, g (T y) = T' (g y) := by
  let φ : K[X] →ₗ[K] V :=
    { toFun := fun P => aeval T P x
      map_add' := fun P Q => by simp
      map_smul' := fun c P => by simp }
  let φ' : K[X] →ₗ[K] V :=
    { toFun := fun P => aeval T' P x'
      map_add' := fun P Q => by simp
      map_smul' := fun c P => by simp }
  have hφ : ∀ P, φ P = aeval T P x := fun P => rfl
  have hφ' : ∀ P, φ' P = aeval T' P x' := fun P => rfl
  have hker : LinearMap.ker φ = LinearMap.ker φ' := by
    ext P
    simp only [LinearMap.mem_ker, hφ, hφ']
    constructor
    · intro h
      obtain ⟨Q, rfl⟩ := hx P h
      rw [mul_comm, aeval_mul_apply, hfT', LinearMap.zero_apply, map_zero]
    · intro h
      obtain ⟨Q, rfl⟩ := hx' P h
      rw [mul_comm, aeval_mul_apply, hfT, LinearMap.zero_apply, map_zero]
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨P, hP⟩ := hs y; exact ⟨P, hP⟩
  have hsurj' : Function.Surjective φ' := fun y => by
    obtain ⟨P, hP⟩ := hs' y; exact ⟨P, hP⟩
  let e := φ.quotKerEquivOfSurjective hsurj
  let e' := φ'.quotKerEquivOfSurjective hsurj'
  let g : V ≃ₗ[K] V := e.symm.trans ((Submodule.quotEquivOfEq _ _ hker).trans e')
  have hg : ∀ P, g (φ P) = φ' P := by
    intro P
    have : e.symm (φ P) = Submodule.Quotient.mk P := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [g, LinearEquiv.trans_apply, this]
    rfl
  refine ⟨g, fun y => ?_⟩
  obtain ⟨P, rfl⟩ := hsurj y
  have h1 : T (φ P) = φ (X * P) := by
    rw [hφ, hφ, aeval_mul_apply, aeval_X]
  have h2 : T' (φ' P) = φ' (X * P) := by
    rw [hφ', hφ', aeval_mul_apply, aeval_X]
  rw [h1, hg, hg, ← h2]

end CFSG.LeanEval.Ore.GLCore
