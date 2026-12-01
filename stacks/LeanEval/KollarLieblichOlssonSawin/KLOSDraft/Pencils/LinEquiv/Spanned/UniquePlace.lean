module

public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental

set_option maxSynthPendingDepth 3

/-!
# Leaf 1 of book 6.5.7 (b): a unique place over `h = 0` with `e = f = 1` forces `E = k(h)`

Pure field theory (cluster P-lin). Let `E ⊃ k(h)` be a finite extension of the rational function
field `k(h)` (char `0`). Suppose `V₁` is a valuation subring of `E` containing `k` in which `h` is a
nonunit generating the maximal ideal (`e = 1`), every element of `V₁` integral over `k[h]` is
congruent to a constant modulo the maximal ideal (`f = 1`), and `V₁` is the only valuation subring
of `E` containing `k` in which `h` is a nonunit (one place over `h = 0`). Then `E = k(h)`.

Proof (Nakayama): `S` = integral closure of `A = k[h]` in `E` is a finite `A`-module
(`IsIntegralClosure.finite`; separable by char `0`) and is integrally closed in `E`, so is the
intersection of the valuation subrings containing it; those are `V₁` and rings where `h` is a unit,
hence `(s - c)/h ∈ S` and `S = k + hS`; Nakayama gives `r ∈ 1 + (h)` with `r S ⊆ A`, so `S ⊆ k(h)`;
every `x ∈ E` has a multiple `d x ∈ S` with `d ∈ A`.
-/

@[expose] public noncomputable section

open Polynomial
open scoped Pointwise

universe u

namespace KLOS.Plin


theorem nakayama_aux {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] [Module.Finite A S]
    (h : A)
    (hS : ∀ s : S, ∃ c : A, ∃ t : S, s = algebraMap A S c + algebraMap A S h * t) :
    ∃ r : A, r - 1 ∈ Ideal.span {h} ∧ ∀ s : S, ∃ a : A, algebraMap A S r * s = algebraMap A S a := by
  let I : Ideal A := Ideal.span {h}
  let N : Submodule A S := Submodule.span A {1}
  have hle : (⊤ : Submodule A S) ≤ N ⊔ I • (⊤ : Submodule A S) := by
    intro s _
    obtain ⟨c, t, hst⟩ := hS s
    have : s = c • (1 : S) + h • t := by
      rw [hst, Algebra.smul_def, Algebra.smul_def, mul_one]
    rw [this]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial)
  obtain ⟨r, hr1, hrN⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := I) (N := N) (N' := ⊤) (P := ⊤) Module.Finite.fg_top le_rfl hle
  refine ⟨r, hr1, fun s => ?_⟩
  have : r • s ∈ N := hrN (Submodule.smul_mem_pointwise_smul s r ⊤ trivial)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
  exact ⟨a, by rw [← Algebra.smul_def, ← ha, Algebra.smul_def, mul_one]⟩



open scoped IntermediateField.algebraAdjoinAdjoin in
theorem eq_of_unique_place {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (h : K)
    (hh : Transcendental k h) (E : IntermediateField (IntermediateField.adjoin k {h}) K)
    [FiniteDimensional (IntermediateField.adjoin k {h}) E] (hhE : h ∈ E)
    (V₁ : ValuationSubring E)
    (hhV : (⟨h, hhE⟩ : E) ∈ V₁.nonunits)
    (hunif : ∀ x ∈ V₁.nonunits, x / (⟨h, hhE⟩ : E) ∈ V₁)
    (hkV₁ : ∀ c : k, algebraMap k E c ∈ V₁)
    (hres : ∀ x ∈ V₁, IsIntegral (Algebra.adjoin k {h}) (x : K) →
      ∃ c : k, x - algebraMap k E c ∈ V₁.nonunits)
    (huniq : ∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) →
      (⟨h, hhE⟩ : E) ∈ V.nonunits → V = V₁) :
    ∀ x ∈ E, x ∈ IntermediateField.adjoin k {h} := by
  have hAint : IsIntegrallyClosed (Algebra.adjoin k {h}) := IsIntegrallyClosed.of_equiv
    (Polynomial.algEquivOfTranscendental k h hh).toRingEquiv
  have hAnoeth : IsNoetherianRing (Algebra.adjoin k {h}) :=
    isNoetherianRing_of_ringEquiv _ (Polynomial.algEquivOfTranscendental k h hh).toRingEquiv
  haveI : CharZero (IntermediateField.adjoin k {h}) := charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {h})).injective
  haveI : PerfectField (IntermediateField.adjoin k {h}) := PerfectField.ofCharZero
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin k {h}) E := Algebra.IsAlgebraic.of_finite (IntermediateField.adjoin k {h}) E
  haveI : Algebra.IsSeparable (IntermediateField.adjoin k {h}) E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  letI : Algebra (Algebra.adjoin k {h}) E := ((algebraMap (IntermediateField.adjoin k {h}) E).comp (algebraMap (Algebra.adjoin k {h}) (IntermediateField.adjoin k {h}))).toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k {h}) (IntermediateField.adjoin k {h}) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let S := integralClosure (Algebra.adjoin k {h}) E
  haveI : Module.Finite (Algebra.adjoin k {h}) S := IsIntegralClosure.finite (Algebra.adjoin k {h}) (IntermediateField.adjoin k {h}) E S
  haveI : IsScalarTower (Algebra.adjoin k {h}) E K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h' : E := ⟨h, hhE⟩
  have hAh : h ∈ Algebra.adjoin k {h} := Algebra.self_mem_adjoin_singleton k h
  -- `A ⊆ V` for valuation subrings `V ∋ h'` containing `k`
  have hAV : ∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) → h' ∈ V →
      ∀ a : Algebra.adjoin k {h}, algebraMap (Algebra.adjoin k {h}) E a ∈ V := by
    intro V hk hhV a
    obtain ⟨a, ha⟩ := a
    have : ∃ e : E, (e : K) = a ∧ e ∈ V := by
      refine Algebra.adjoin_induction (p := fun y _ => ∃ e : E, (e : K) = y ∧ e ∈ V) ?_ ?_ ?_ ?_ ha
      · intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨h', rfl, hhV⟩
      · intro c
        exact ⟨algebraMap k E c, rfl, hk c⟩
      · rintro y z - - ⟨e, he, heV⟩ ⟨e', he', heV'⟩
        exact ⟨e + e', by simp [he, he'], add_mem heV heV'⟩
      · rintro y z - - ⟨e, he, heV⟩ ⟨e', he', heV'⟩
        exact ⟨e * e', by simp [he, he'], mul_mem heV heV'⟩
    obtain ⟨e, he, heV⟩ := this
    have : algebraMap (Algebra.adjoin k {h}) E ⟨a, ha⟩ = e := Subtype.ext he.symm
    rw [this]; exact heV
  have hSV : ∀ V : ValuationSubring E, (∀ c : k, algebraMap k E c ∈ V) → h' ∈ V →
      ∀ x ∈ S, x ∈ V := by
    intro V hk hhV x hx
    let f : Algebra.adjoin k {h} →+* V :=
      (algebraMap (Algebra.adjoin k {h}) E).codRestrict V.toSubring (hAV V hk hhV)
    obtain ⟨Q, hQm, hQ⟩ := hx
    have hint : IsIntegral V x := ⟨Q.map f, hQm.map f, by
      rw [Polynomial.eval₂_map]
      exact hQ⟩
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := E)).1 hint
    rw [← hy]; exact y.2
  have hkS : ∀ c : k, algebraMap k E c ∈ S := by
    intro c
    have : algebraMap k E c = algebraMap (Algebra.adjoin k {h}) E (algebraMap k (Algebra.adjoin k {h}) c) :=
      Subtype.ext rfl
    rw [this]
    exact isIntegral_algebraMap
  have hhS : h' ∈ S := by
    have : h' = algebraMap (Algebra.adjoin k {h}) E ⟨h, hAh⟩ := Subtype.ext rfl
    rw [this]
    exact isIntegral_algebraMap
  have key : ∀ x ∈ S, ∃ c : k, (x - algebraMap k E c) / h' ∈ S := by
    intro x hx
    have hxV₁ : x ∈ V₁ := hSV V₁ hkV₁ (ValuationSubring.nonunits_subset hhV) x hx
    have hint : IsIntegral (Algebra.adjoin k {h}) (x : K) := IsIntegral.algebraMap hx
    obtain ⟨c, hc⟩ := hres x hxV₁ hint
    refine ⟨c, ?_⟩
    have hS := Subring.eq_iInf_of_isIntegrallyClosedIn (R := S.toSubring)
    have : (x - algebraMap k E c) / h' ∈ S.toSubring := by
      rw [hS, Subring.mem_iInf]
      rintro ⟨V, hV⟩
      have hk : ∀ c : k, algebraMap k E c ∈ V := fun c => hV (hkS c)
      have hhVV : h' ∈ V := hV hhS
      have hxV : x ∈ V := hV hx
      by_cases hinv : h'⁻¹ ∈ V
      · rw [div_eq_mul_inv]; exact mul_mem (sub_mem hxV (hk c)) hinv
      · have hnon : h' ∈ V.nonunits := (ValuationSubring.mem_nonunits_iff_or V).2 (Or.inr hinv)
        have := huniq V hk hnon
        subst this
        exact hunif _ hc
    exact this
  have hh0 : h ≠ 0 := fun h0 => hh ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h0]⟩
  have hh'0 : h' ≠ 0 := fun h0 => hh0 (congrArg Subtype.val h0)
  have hAF : ∀ a : Algebra.adjoin k {h}, (a : K) ∈ IntermediateField.adjoin k {h} := fun a =>
    IntermediateField.algebra_adjoin_le_adjoin k _ a.2
  let hA : Algebra.adjoin k {h} := ⟨h, hAh⟩
  obtain ⟨r, hr1, hrS⟩ := nakayama_aux (A := Algebra.adjoin k {h}) (S := S) hA (by
    intro s
    obtain ⟨c, hc⟩ := key s.1 s.2
    refine ⟨algebraMap k (Algebra.adjoin k {h}) c, ⟨_, hc⟩, ?_⟩
    apply Subtype.ext
    show (s : E) = algebraMap (Algebra.adjoin k {h}) E (algebraMap k (Algebra.adjoin k {h}) c) +
      algebraMap (Algebra.adjoin k {h}) E hA * ((s - algebraMap k E c) / h')
    have e1 : algebraMap (Algebra.adjoin k {h}) E (algebraMap k (Algebra.adjoin k {h}) c) =
        algebraMap k E c := Subtype.ext rfl
    have e2 : algebraMap (Algebra.adjoin k {h}) E hA = h' := Subtype.ext rfl
    rw [e1, e2, mul_div_cancel₀ _ hh'0]
    ring)
  have hr0 : r ≠ 0 := by
    intro hr
    rw [hr, Ideal.mem_span_singleton'] at hr1
    obtain ⟨a, ha⟩ := hr1
    have ha2 : (a : K) ∈ (aeval (R := k) h).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact a.2
    obtain ⟨p, hp⟩ := ha2
    have h1 : (a : K) * h = -1 := by
      have := congrArg (fun z : Algebra.adjoin k {h} => (z : K)) ha
      simpa [hA] using this
    have h2 : aeval h (p * Polynomial.X + 1) = 0 := by
      simp only [map_add, map_mul, aeval_X, map_one]
      linear_combination h1 + h * hp
    have h3 := transcendental_iff_injective.1 hh (h2.trans (map_zero _).symm)
    have h4 := congrArg (fun q : k[X] => q.coeff 0) h3
    simp at h4
  have hmem : ∀ s : S, ((s : E) : K) ∈ IntermediateField.adjoin k {h} := by
    intro s
    obtain ⟨a, ha⟩ := hrS s
    have h1 : (r : K) * ((s : E) : K) = (a : K) := by
      have := congrArg (fun z : S => ((z : E) : K)) ha
      exact this
    have hr0' : (r : K) ≠ 0 := fun h0 => hr0 (Subtype.ext h0)
    have : ((s : E) : K) = (a : K) / (r : K) := by
      field_simp
      linear_combination h1
    rw [this]
    exact (IntermediateField.adjoin k {h}).div_mem (hAF a) (hAF r)
  intro x hx
  let x' : E := ⟨x, hx⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k {h}) E :=
    (IsFractionRing.comap_isAlgebraic_iff (A := Algebra.adjoin k {h})
      (K := IntermediateField.adjoin k {h}) (C := E)).2 inferInstance
  obtain ⟨d, hd, hdint⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k {h}) x').exists_integral_multiple
  have h1 : x * (d : K) = (((d • x' : E)) : K) := by
    show x * (d : K) = ((algebraMap (Algebra.adjoin k {h}) E d * x' : E) : K)
    show x * (d : K) = (d : K) * x
    ring
  set sx : E := d • x' with hsx
  have hsxS : sx ∈ S := hdint
  have hd0 : (d : K) ≠ 0 := fun h0 => hd (Subtype.ext h0)
  have : x = (sx : K) / (d : K) := by
    field_simp
    linear_combination h1
  rw [this]
  exact (IntermediateField.adjoin k {h}).div_mem (hmem ⟨sx, hsxS⟩) (hAF d)

end KLOS.Plin
end
