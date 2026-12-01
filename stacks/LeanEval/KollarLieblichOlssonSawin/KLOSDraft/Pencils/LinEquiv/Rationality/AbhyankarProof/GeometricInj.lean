module

public import Mathlib.FieldTheory.RatFunc.Luroth
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic

set_option maxSynthPendingDepth 3

/-!
# Abhyankar, node C4iii helpers: injectivity of `E ⊗_k F → L`

If `F/k` has transcendence degree one, `f ∈ F` is transcendental over `k` and `E ⊗_k F` is a domain,
then every `E`-algebra map `φ : E ⊗_k F → L` with `φ (1 ⊗ f)` transcendental over `E` is injective:
`E ⊗_k F` is algebraic over the subring `E[1 ⊗ f]`, on which `φ` is injective.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v w

namespace KLOS.Abh.C4

variable {k : Type u} [Field k] {F : Type v} [Field F] [Algebra k F]

/-- In transcendence degree one every element is algebraic over `k[f]`, `f` transcendental. -/
lemma isAlgebraic_adjoin_singleton (h1 : Algebra.trdeg k F = 1) {f : F} (hf : Transcendental k f)
    (x : F) : IsAlgebraic (Algebra.adjoin k {f}) x := by
  by_contra hx
  have hind : AlgebraicIndependent k (fun _ : PUnit.{v + 1} => f) :=
    (algebraicIndependent_unique_type_iff).2 hf
  have hr : Set.range (fun _ : PUnit.{v + 1} => f) = {f} := Set.range_const
  have h2 := (hind.option_iff_transcendental x).2 (by rw [hr]; exact hx)
  have hle := h2.cardinalMk_le_trdeg
  rw [h1, Cardinal.mk_option] at hle
  norm_num at hle

variable {E : Type w} [Field E] [Algebra k E]

/-- The subring `E[1 ⊗ f]` of `E ⊗_k F`. -/
abbrev polySub (f : F) : Subalgebra E (E ⊗[k] F) := Algebra.adjoin E {(1 : E) ⊗ₜ[k] f}

lemma includeRight_mem_polySub (f : F) (y : F) (hy : y ∈ Algebra.adjoin k {f}) :
    Algebra.TensorProduct.includeRight (R := k) (A := E) y ∈ polySub (k := k) (E := E) f := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.1 hx
    exact Algebra.subset_adjoin rfl
  | algebraMap c =>
    have : Algebra.TensorProduct.includeRight (R := k) (A := E) (algebraMap k F c) =
        algebraMap E (E ⊗[k] F) (algebraMap k E c) := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k E (E ⊗[k] F)]
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

lemma isAlgebraic_one_tmul (h1 : Algebra.trdeg k F = 1) {f : F} (hf : Transcendental k f) (x : F) :
    IsAlgebraic (polySub (k := k) (E := E) f) ((1 : E) ⊗ₜ[k] x) := by
  obtain ⟨P, hP0, hP⟩ := isAlgebraic_adjoin_singleton h1 hf x
  let g : Algebra.adjoin k {f} →+* E ⊗[k] F :=
    (Algebra.TensorProduct.includeRight (R := k) (A := E)).toRingHom.comp
      (Algebra.adjoin k {f}).val.toRingHom
  let h : Algebra.adjoin k {f} →+* polySub (k := k) (E := E) f :=
    g.codRestrict (polySub (k := k) (E := E) f)
      (fun b => includeRight_mem_polySub f b.1 b.2)
  have hinj : Function.Injective h := by
    intro a b hab
    have : g a = g b := congrArg Subtype.val hab
    exact Subtype.ext (Algebra.TensorProduct.includeRight_injective
      (algebraMap k E).injective this)
  refine ⟨P.map h, (Polynomial.map_ne_zero_iff hinj).2 hP0, ?_⟩
  have hc : (algebraMap (polySub (k := k) (E := E) f) (E ⊗[k] F)).comp h = g := rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
  have := Polynomial.hom_eval₂ P (Algebra.adjoin k {f}).val.toRingHom
    (Algebra.TensorProduct.includeRight (R := k) (A := E)).toRingHom x
  have h3 : Polynomial.eval₂ (Algebra.adjoin k {f}).val.toRingHom x P = 0 := hP
  simp only [h3, map_zero] at this
  exact this.symm

lemma isAlgebraic_polySub (h1 : Algebra.trdeg k F = 1) {f : F} (hf : Transcendental k f)
    [IsDomain (E ⊗[k] F)] (a : E ⊗[k] F) : IsAlgebraic (polySub (k := k) (E := E) f) a := by
  have : a ∈ Subalgebra.algebraicClosure (polySub (k := k) (E := E) f) (E ⊗[k] F) := by
    induction a using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul e x =>
      have : e ⊗ₜ[k] x = algebraMap E (E ⊗[k] F) e * ((1 : E) ⊗ₜ[k] x) := by
        simp [Algebra.TensorProduct.algebraMap_apply]
      rw [this]
      refine mul_mem ?_ (isAlgebraic_one_tmul h1 hf x)
      have : algebraMap E (E ⊗[k] F) e =
          algebraMap (polySub (k := k) (E := E) f) (E ⊗[k] F)
            (algebraMap E (polySub (k := k) (E := E) f) e) := rfl
      rw [this]
      exact isAlgebraic_algebraMap _
  exact this

/-- Injectivity of `E ⊗_k F → L`. -/
lemma injective_of_transcendental (h1 : Algebra.trdeg k F = 1) {f : F} (hf : Transcendental k f)
    [IsDomain (E ⊗[k] F)] {L : Type*} [CommRing L] [Algebra E L] (φ : E ⊗[k] F →ₐ[E] L)
    (ht : Transcendental E (φ ((1 : E) ⊗ₜ[k] f))) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hne := Ideal.comap_ne_bot_of_algebraic_mem (R := polySub (k := k) (E := E) f)
    (I := RingHom.ker φ.toRingHom) ha0 (by simpa using ha) (isAlgebraic_polySub h1 hf a)
  obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hr' : φ (r : E ⊗[k] F) = 0 := by simpa [Ideal.under] using hr
  obtain ⟨p, hp⟩ : ∃ p : Polynomial E, Polynomial.aeval ((1 : E) ⊗ₜ[k] f) p = (r : E ⊗[k] F) := by
    have h : (r : E ⊗[k] F) ∈ Algebra.adjoin E {(1 : E) ⊗ₜ[k] f} := r.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    exact h
  rw [← hp, ← Polynomial.aeval_algHom_apply] at hr'
  have hp0 : p = 0 := by
    by_contra hp0
    exact ht ⟨p, hp0, hr'⟩
  apply hr0
  apply Subtype.ext
  rw [← hp, hp0]; simp

end KLOS.Abh.C4

end
