module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic

set_option maxSynthPendingDepth 3

/-!
# Transcendence degree facts

Two small transcendence-degree facts used for spanned pencils: a simple transcendental
extension has transcendence degree one, and an intermediate field algebraic over a subfield
`F₀ ≤ E` has the same transcendence degree as `F₀`.

## Main results
* `KLOS.Plin.trdeg_adjoin_simple` : `trdeg k k(g) = 1` for `g` transcendental over `k`.
* `KLOS.Plin.trdeg_eq_of_le_of_isAlgebraic` : `F₀ ≤ E` with `E` algebraic over `F₀` implies equal
  transcendence degrees.
-/

@[expose] public noncomputable section

open Polynomial

universe u v

namespace KLOS.Plin

/-- `trdeg_k k(g) = 1` for `g` transcendental over `k`. -/
theorem trdeg_adjoin_simple {k : Type u} {K : Type u} [Field k] [Field K] [Algebra k K] {g : K}
    (hg : Transcendental k g) : Algebra.trdeg k (IntermediateField.adjoin k {g}) = 1 := by
  set F := IntermediateField.adjoin k {g} with hF
  let g' : F := ⟨g, IntermediateField.mem_adjoin_simple_self k g⟩
  let x : PUnit.{u + 1} → F := fun _ => g'
  have hind : AlgebraicIndependent k x := by
    rw [algebraicIndependent_unique_type_iff]
    show Transcendental k g'
    rw [Transcendental, IntermediateField.isAlgebraic_iff]
    exact hg
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    constructor
    intro z
    by_cases hz0 : z = 0
    · rw [hz0]; exact isAlgebraic_zero
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k (z : K)).1 z.2
    have hmem : ∀ r : k[X], Polynomial.aeval g' r ∈ Algebra.adjoin k (Set.range x) := by
      intro r
      have : Set.range x = {g'} := by ext; simp [x]
      rw [this]
      exact Polynomial.aeval_mem_adjoin_singleton k g'
    have hcoe : ∀ r : k[X], ((Polynomial.aeval g' r : F) : K) = Polynomial.aeval g r := fun r =>
      (Polynomial.aeval_algHom_apply F.val g' r).symm
    have hq0 : q ≠ 0 := by
      rintro rfl
      apply hz0
      apply Subtype.ext
      simpa using hpq
    have hqne : Polynomial.aeval g' q ≠ 0 := by
      intro h
      apply hg
      refine ⟨q, hq0, ?_⟩
      have := congrArg (fun t : F => (t : K)) h
      rwa [hcoe, ZeroMemClass.coe_zero] at this
    have hzq : z * Polynomial.aeval g' q = Polynomial.aeval g' p := by
      apply Subtype.ext
      have h1 : (z : K) * (Polynomial.aeval g q) = Polynomial.aeval g p := by
        have : Polynomial.aeval g q ≠ 0 := fun h => hg ⟨q, hq0, h⟩
        rw [hpq]; field_simp
      rw [hcoe p, IntermediateField.coe_mul, hcoe q]; exact h1
    let A := Algebra.adjoin k (Set.range x)
    let P : A[X] := C ⟨Polynomial.aeval g' q, hmem q⟩ * X - C ⟨Polynomial.aeval g' p, hmem p⟩
    refine ⟨P, ?_, ?_⟩
    · intro hP
      have := congrArg (fun t : A[X] => t.coeff 1) hP
      simp [P, coeff_C, coeff_X] at this
      exact hqne (by simpa using congrArg Subtype.val this)
    · simp only [P, map_sub, map_mul, aeval_C, aeval_X]
      show (Polynomial.aeval g' q) * z - Polynomial.aeval g' p = 0
      rw [mul_comm, hzq]; simp
  have hbasis : IsTranscendenceBasis k x :=
    (hind.isTranscendenceBasis_iff_isAlgebraic).2 halg
  have := hbasis.cardinalMk_eq_trdeg
  simpa using this.symm

/-- Passing to an algebraic extension inside `K` does not change `trdeg`. -/
theorem trdeg_eq_of_le_of_isAlgebraic {k K : Type u} [Field k] [Field K] [Algebra k K]
    {F₀ E : IntermediateField k K} (hle : F₀ ≤ E) (halg : ∀ x ∈ E, IsAlgebraic F₀ x) :
    Algebra.trdeg k E = Algebra.trdeg k F₀ := by
  letI : Algebra F₀ E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower k F₀ E := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : IsScalarTower F₀ E K := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : Algebra.IsAlgebraic F₀ E := by
    constructor
    intro x
    exact (isAlgebraic_algebraMap_iff (R := F₀) (S := E) (A := K) E.val.injective).1
      (halg x.1 x.2)
  have := trdeg_add_eq k F₀ (A := E)
  have h0 : Algebra.trdeg F₀ E = 0 := trdeg_eq_zero
  rw [h0, add_zero] at this
  exact this.symm

end KLOS.Plin

end
