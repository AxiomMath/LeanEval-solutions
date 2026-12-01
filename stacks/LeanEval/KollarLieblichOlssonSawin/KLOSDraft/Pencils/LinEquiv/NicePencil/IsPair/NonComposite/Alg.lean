module

public import Mathlib.FieldTheory.RatFunc.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite.Alg.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite.Alg.Setup

set_option maxSynthPendingDepth 3

/-!
# Unique place of ramification and residue degree one forces equality (field theory)

Let `F = k(u)` (`u` transcendental over `k`, char `0`), `F' ⊇ F` a finite extension (algebraic and
finitely generated), `W` a valuation subring of `F'` containing `k` such that `u` is a uniformizer
of `W` (`𝔪_W = (u)`, i.e. ramification index `1`), residue degree one in the sense that every
element of `W` whose residue is algebraic over `k` is congruent to a constant, and `W` is the
*only* valuation subring of `F'` containing `k` in which `u` is a nonunit (i.e. the only place of
`F'` over the place `u = 0` of `F`).  Then `F' = F`.

Proof (fundamental equality `∑ e_i f_i = [F' : F]`, here with a single term `e = f = 1`):
`R = k[u]_{(u)}` is a DVR, `S` the integral closure of `R` in `F'`; `S` is a Dedekind domain,
finite free over `R` of rank `n = [F' : F]` (`F'/F` separable of finite degree),
`dim_k S/uS = n` (`Ideal.finrank_quotient_map` or `Ideal.sum_ramification_inertia`).  Each maximal
ideal `P` of `S` gives a valuation subring `S_P` of `F'` containing `k` with `u ∈ 𝔪`, so `S_P = W`
by uniqueness; hence `S` is local, `S = W`, `uS = 𝔪_W` and `S/uS = W/𝔪_W = k`, so `n = 1`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.NicePencil.IsPairProof

open Polynomial AlgCore

theorem le_adjoin_of_unique_place {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    (u : K) (hu : Transcendental k u) (F' : IntermediateField k K) [Algebra.EssFiniteType k F']
    (huF : u ∈ F')
    (halg : ∀ a ∈ F', IsAlgebraic (IntermediateField.adjoin k {u}) a)
    (W : ValuationSubring F')
    (hWk : ∀ c : k, algebraMap k F' c ∈ W)
    (hWu : W.valuation ⟨u, huF⟩ < 1)
    (hWunif : ∀ z : F', W.valuation z < 1 → W.valuation z ≤ W.valuation ⟨u, huF⟩)
    (hres : ∀ z : F', z ∈ W → ∀ p : Polynomial k, p ≠ 0 →
      W.valuation (Polynomial.aeval z p) < 1 → ∃ c : k, W.valuation (z - algebraMap k F' c) < 1)
    (huniq : ∀ W' : ValuationSubring F', (∀ c : k, algebraMap k F' c ∈ W') →
      W'.valuation ⟨u, huF⟩ < 1 → W' = W) :
    ∀ a ∈ F', a ∈ IntermediateField.adjoin k {u} := by
  classical
  have hinj0 : Function.Injective (Polynomial.aeval u : k[X] →ₐ[k] K) :=
    transcendental_iff_injective.1 hu
  set u' : F' := ⟨u, huF⟩ with hu'
  have e : ∀ p : k[X], ((Polynomial.aeval u' p : F') : K) = Polynomial.aeval u p :=
    fun p => (Polynomial.aeval_algHom_apply F'.val u' p).symm
  have hinj : Function.Injective (Polynomial.aeval u' : k[X] →ₐ[k] F') := by
    intro p q h
    apply hinj0
    rw [← e, ← e, h]
  letI : Algebra k[X] F' := (Polynomial.aeval u').toRingHom.toAlgebra
  have hAlg : ∀ p : k[X], algebraMap k[X] F' p = Polynomial.aeval u' p := fun p => rfl
  have hX : algebraMap k[X] F' Polynomial.X = u' := by rw [hAlg]; simp
  haveI : IsScalarTower k k[X] F' :=
    IsScalarTower.of_algebraMap_eq (fun c => by rw [hAlg]; simp)
  let f : RatFunc k →ₐ[k] F' := RatFunc.liftAlgHom (Polynomial.aeval u')
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)
  letI : Algebra (RatFunc k) F' := f.toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) F' :=
    IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  haveI : IsScalarTower k[X] (RatFunc k) F' := IsScalarTower.of_algebraMap_eq (fun p => by
    have := RatFunc.liftAlgHom_apply_div (Polynomial.aeval u') (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj) p 1
    simpa [hAlg, f, RingHom.algebraMap_toAlgebra] using this.symm)
  letI : Algebra k[X] K := (Polynomial.aeval u).toRingHom.toAlgebra
  haveI hFR := isFractionRing_adjoin (k := k) u hinj0
  letI := adjoinAlgebra (k := k) u
  haveI : IsScalarTower k[X] (IntermediateField.adjoin k {u}) K :=
    IsScalarTower.of_algebraMap_eq (fun p => by
      show Polynomial.aeval u p = _
      rw [IntermediateField.algebraMap_apply, algebraMap_adjoin_coe])
  haveI : IsScalarTower k[X] F' K :=
    IsScalarTower.of_algebraMap_eq (fun p => (e p).symm)
  haveI : Algebra.IsAlgebraic (RatFunc k) F' := ⟨fun a => by
    have h1 : IsAlgebraic (IntermediateField.adjoin k {u}) (a : K) := halg a a.2
    have h2 : IsAlgebraic k[X] (a : K) :=
      (IsFractionRing.isAlgebraic_iff k[X] (IntermediateField.adjoin k {u}) K).2 h1
    have h3 : IsAlgebraic k[X] a :=
      (isAlgebraic_algebraMap_iff (R := k[X]) (A := K) (S := F') Subtype.val_injective).1 h2
    exact (IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) F').1 h3⟩
  haveI : Algebra.EssFiniteType (RatFunc k) F' := Algebra.EssFiniteType.of_comp k _ _
  haveI : FiniteDimensional (RatFunc k) F' :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  have key : Module.finrank (RatFunc k) F' = 1 :=
    finrank_ratFunc_eq_one (k := k) (L := F') W hWk (by rw [hX]; exact hWu)
      (by rw [hX]; exact hWunif) hres (fun W' h1 h2 => huniq W' h1 (by rw [hX] at h2; exact h2))
  intro a ha
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : F') one_ne_zero).1 key ⟨a, ha⟩
  have hc' : f c = ⟨a, ha⟩ := by
    rw [← hc, Algebra.smul_def, mul_one]; rfl
  have h4 : (Polynomial.aeval u' c.num / Polynomial.aeval u' c.denom : F') = ⟨a, ha⟩ := by
    rw [← hc', ← RatFunc.liftAlgHom_apply_div (Polynomial.aeval u')
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj), RatFunc.num_div_denom]
  refine (IntermediateField.mem_adjoin_simple_iff k a).2 ⟨c.num, c.denom, ?_⟩
  have h5 := congrArg (fun x : F' => (x : K)) h4
  simpa [e] using h5.symm

end KLOS.NicePencil.IsPairProof

end
