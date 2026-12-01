module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Valuation.LocalSubring

set_option maxSynthPendingDepth 3

/-!
# Places of a function field of one variable (cluster P-core, helper for `horizontal_dense`)

Let `F/k` be finitely generated of transcendence degree one, `char k = 0`. A *place* is a valuation
subring `V ≠ F` of `F` containing `k`. We record the structure used in `horizontal_dense`:

* a Dedekind domain `S₀`, finitely generated as a `k`-algebra, with fraction field `F`
  (the integral closure of `k[a]` in `F` for a transcendental `a ∈ F`; finite over `k[a]` because
  `F/k(a)` is finite separable in characteristic zero);
* every nonzero `c ∈ F` is a unit at all but finitely many places (the places with `c ∉ V^×` lie
  over the finitely many primes of `k[c]` or `k[c⁻¹]` containing `c` resp. `c⁻¹`, and a valuation
  ring of `F` containing the integral closure `S_c` of `k[c]` is `(S_c)_𝔭`);
* every place `V` containing `S₀` is the localization of `S₀` at the nonzero prime `𝔭 = 𝔪_V ∩ S₀`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.FibresB.Places

open Polynomial

variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]

/-- An element integral over a ring mapping into a valuation subring lies in it. -/
theorem mem_of_isIntegral (V : ValuationSubring F) {R : Type*} [CommRing R] [Algebra R F]
    (hR : ∀ r : R, algebraMap R F r ∈ V) {x : F} (hx : IsIntegral R x) : x ∈ V := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : R →+* V := (algebraMap R F).codRestrict V.toSubring hR
  have : IsIntegral V x := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact hpx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact y.2

/-- A valuation subring containing a Dedekind domain `S` with fraction field `F` is the
localization of `S` at the prime `𝔪_V ∩ S`. -/
theorem exists_prime_of_le (S : Subalgebra k F) [IsDedekindDomain S] [IsFractionRing S F]
    (V : ValuationSubring F) (hV : V ≠ ⊤) (hS : ∀ x ∈ S, x ∈ V) :
    ∃ 𝔭 : Ideal S, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (∀ s : S, s ∈ 𝔭 ↔ V.valuation (algebraMap S F s) < 1) ∧
      ∀ x : F, x ∈ V ↔ ∃ a b : S, b ∉ 𝔭 ∧ x * b = a := by
  let f : S →+* V := (algebraMap S F).codRestrict V.toSubring (fun s => hS s s.2)
  let 𝔭 := Ideal.comap f (IsLocalRing.maximalIdeal V)
  have hmem : ∀ s : S, s ∈ 𝔭 ↔ V.valuation (algebraMap S F s) < 1 := fun s =>
    (Ideal.mem_comap).trans (V.valuation_lt_one_iff (f s))
  have hle : ∀ s : S, V.valuation (algebraMap S F s) ≤ 1 := fun s =>
    (V.valuation_le_one_iff _).mpr (hS s s.2)
  have hunit : ∀ s : S, s ∉ 𝔭 → V.valuation (algebraMap S F s) = 1 := fun s hs =>
    le_antisymm (hle s) (not_lt.mp (fun h => hs ((hmem s).mpr h)))
  have hback : ∀ x : F, (∃ a b : S, b ∉ 𝔭 ∧ x * b = a) → x ∈ V := by
    rintro x ⟨a, b, hb, hx⟩
    rw [← V.valuation_le_one_iff]
    have := congrArg V.valuation (show x * algebraMap S F b = algebraMap S F a from hx)
    rw [map_mul, hunit b hb, mul_one] at this
    rw [this]; exact hle a
  have h𝔭 : 𝔭.IsPrime := Ideal.comap_isPrime f _
  have hne : 𝔭 ≠ ⊥ := by
    intro h0
    apply hV
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
    refine hback _ ⟨a, b, ?_, ?_⟩
    · rw [h0, Ideal.mem_bot]; exact nonZeroDivisors.ne_zero hb
    · have : (algebraMap S F b) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
      field_simp
      exact mul_comm _ _
  refine ⟨𝔭, h𝔭, hne, hmem, fun x => ⟨fun hx => ?_, hback x⟩⟩
  -- the localization at `𝔭` is a valuation ring
  let L := Localization.AtPrime 𝔭
  haveI : IsDiscreteValuationRing L :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hne L
  have hinj : Function.Injective (algebraMap S L) :=
    IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hb0 : (algebraMap S F b) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap S L a) (algebraMap S L b)
  obtain ⟨⟨s, t⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl c
  have ht0 : (t : S) ≠ 0 := fun h => t.2 (h ▸ 𝔭.zero_mem)
  have htF : algebraMap S F t ≠ 0 := by
    simpa using (IsFractionRing.injective S F).ne ht0
  rcases hc with hc | hc
  · -- `a * s = b * t`
    have hst : a * s = b * (t : S) := by
      apply hinj
      have := congrArg (· * algebraMap S L t) hc
      simp only [mul_assoc, IsLocalization.mk'_spec] at this
      simpa [map_mul] using this
    have hstF : algebraMap S F a * algebraMap S F s = algebraMap S F b * algebraMap S F t := by
      rw [← map_mul, ← map_mul, hst]
    by_cases hs : s ∈ 𝔭
    · exfalso
      have ha0 : algebraMap S F a ≠ 0 := by
        intro h; rw [h, zero_mul] at hstF; exact mul_ne_zero hb0 htF hstF.symm
      have h1 := (V.valuation_le_one_iff _).mpr hx
      have h2 : V.valuation (algebraMap S F s) < 1 := (hmem s).mp hs
      have key : (algebraMap S F a / algebraMap S F b) * (algebraMap S F s / algebraMap S F t)
          = 1 := by
        field_simp; rw [hstF]
      have hz : V.valuation (algebraMap S F s / algebraMap S F t) < 1 := by
        rw [map_div₀, hunit t t.2, div_one]; exact h2
      have h4 : V.valuation ((algebraMap S F a / algebraMap S F b) *
          (algebraMap S F s / algebraMap S F t)) < 1 := by
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hz
      rw [key, map_one] at h4
      exact lt_irrefl _ h4
    · refine ⟨t, s, hs, ?_⟩
      field_simp
      simpa [mul_comm] using hstF
  · -- `b * s = a * t`
    have hst : b * s = a * (t : S) := by
      apply hinj
      have := congrArg (· * algebraMap S L t) hc
      simp only [mul_assoc, IsLocalization.mk'_spec] at this
      simpa [map_mul] using this
    have hstF : algebraMap S F b * algebraMap S F s = algebraMap S F a * algebraMap S F t := by
      rw [← map_mul, ← map_mul, hst]
    refine ⟨s, t, t.2, ?_⟩
    field_simp
    simpa [mul_comm] using hstF.symm

/-- The places containing a Dedekind model `S` at which a nonzero `t ∈ S` vanishes are finitely
many. -/
theorem finite_of_le (S : Subalgebra k F) [IsDedekindDomain S] [IsFractionRing S F] (t : S)
    (ht : t ≠ 0) :
    {V : ValuationSubring F | V ≠ ⊤ ∧ (∀ x ∈ S, x ∈ V) ∧ (t : F)⁻¹ ∉ V}.Finite := by
  have htF : (t : F) ≠ 0 := fun h => ht (Subtype.ext h)
  let T : Set (Ideal S) := {P | P.IsPrime ∧ P ≠ ⊥ ∧ t ∈ P}
  have hT : T.Finite := by
    have hI : Ideal.span {t} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ht
    refine ((Ideal.finite_factors hI).image
      (fun v : IsDedekindDomain.HeightOneSpectrum S => v.asIdeal)).subset ?_
    rintro P ⟨hP, hne, htP⟩
    refine ⟨⟨P, hP, hne⟩, ?_, rfl⟩
    show P ∣ Ideal.span {t}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact htP
  let f : ValuationSubring F → Set S := fun V => {s | V.valuation (algebraMap S F s) < 1}
  refine Set.Finite.of_finite_image (f := f) ((hT.image (fun P : Ideal S => (P : Set S))).subset ?_) ?_
  · rintro _ ⟨V, ⟨hV, hS, htV⟩, rfl⟩
    obtain ⟨𝔭, h𝔭, hne, hmem, hiff⟩ := exists_prime_of_le S V hV hS
    refine ⟨𝔭, ⟨h𝔭, hne, ?_⟩, Set.ext fun s => hmem s⟩
    by_contra htp
    exact htV ((hiff _).mpr ⟨1, t, htp, by simp [htF]⟩)
  · rintro V ⟨hV, hS, -⟩ W ⟨hW, hSW, -⟩ hVW
    obtain ⟨𝔭, -, -, hmem, hiff⟩ := exists_prime_of_le S V hV hS
    obtain ⟨𝔮, -, -, hmem', hiff'⟩ := exists_prime_of_le S W hW hSW
    have : 𝔭 = 𝔮 := by
      ext s
      rw [hmem, hmem']
      exact Set.ext_iff.mp hVW s
    subst this
    ext x
    rw [hiff, hiff']

/-- Given a transcendental `t`, the integral closure of `k[t]` in `F` is a Dedekind model. -/
theorem exists_model [CharZero k] (hF : Algebra.trdeg k F = 1) [Algebra.EssFiniteType k F]
    (t : F) (ht : Transcendental k t) :
    ∃ S : Subalgebra k F, t ∈ S ∧ S.FG ∧ IsDedekindDomain S ∧ IsFractionRing S F ∧
      ∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) → t ∈ V → ∀ x ∈ S, x ∈ V := by
  let K' := IntermediateField.adjoin k {t}
  let e := RatFunc.algEquivOfTranscendental t ht
  letI : Algebra k[X] K' := (e.toRingHom.comp (algebraMap k[X] (RatFunc k))).toAlgebra
  haveI : IsFractionRing k[X] K' :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X])
      { e.toRingEquiv with commutes' := fun _ => rfl }
  letI : Algebra k[X] F := ((algebraMap K' F).comp (algebraMap k[X] K')).toAlgebra
  haveI : IsScalarTower k[X] K' F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hC : ∀ a : k, algebraMap k[X] F (C a) = algebraMap k F a := by
    intro a
    show algebraMap K' F (e (algebraMap k[X] (RatFunc k) (C a))) = _
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k), e.commutes,
      ← IsScalarTower.algebraMap_apply]
  have hX : algebraMap k[X] F X = t := by
    show algebraMap K' F (e (algebraMap k[X] (RatFunc k) X)) = _
    rw [RatFunc.algebraMap_X]
    exact RatFunc.algEquivOfTranscendental_X t ht
  haveI : IsScalarTower k k[X] F := IsScalarTower.of_algebraMap_eq (fun a => (hC a).symm)
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by simp [hF])
  haveI : Algebra.IsAlgebraic K' F := by
    have := hb.isAlgebraic_field
    rwa [Set.range_const] at this
  haveI : Algebra.EssFiniteType K' F := Algebra.EssFiniteType.of_comp k K' F
  haveI : Module.Finite K' F := Algebra.finite_of_essFiniteType_of_isAlgebraic
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap k K').injective
  haveI : Algebra.IsSeparable K' F := Algebra.IsSeparable.of_integral K' F
  let S' := integralClosure k[X] F
  haveI : IsDedekindDomain S' := integralClosure.isDedekindDomain k[X] K' F
  haveI : IsFractionRing S' F := integralClosure.isFractionRing_of_finite_extension K' F
  haveI : Module.Finite k[X] S' := IsIntegralClosure.finite k[X] K' F S'
  refine ⟨S'.restrictScalars k, ?_, ?_, inferInstanceAs (IsDedekindDomain S'),
    inferInstanceAs (IsFractionRing S' F), ?_⟩
  · rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff, ← hX]
    exact isIntegral_algebraMap
  · rw [Subalgebra.fg_iff_finiteType]
    haveI : Algebra.FiniteType k S' := Algebra.FiniteType.trans (S := k[X]) inferInstance
      inferInstance
    exact this
  · intro V hk htV x hx
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hx
    refine mem_of_isIntegral V (fun p => ?_) hx
    induction p using Polynomial.induction_on with
    | C a => rw [hC]; exact hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul, hX]; exact mul_mem h htV

end KLOS.FibresB.Places

namespace KLOS.FibresB

theorem exists_dedekind_model {k : Type u} [Field k] [CharZero k] {K : Type u} [Field K]
    [Algebra k K] (F : IntermediateField k K) (hF : Algebra.trdeg k F = 1)
    [Algebra.EssFiniteType k F] :
    ∃ S₀ : Subalgebra k F, S₀.FG ∧ IsDedekindDomain S₀ ∧ IsFractionRing S₀ F ∧
      (∀ c : F, c ≠ 0 →
        {V : ValuationSubring F | (∀ a : k, algebraMap k F a ∈ V) ∧ V ≠ ⊤ ∧
          ¬ (c ∈ V ∧ c⁻¹ ∈ V)}.Finite) ∧
      (∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) → V ≠ ⊤ →
        (∀ x ∈ S₀, x ∈ V) →
        ∃ 𝔭 : Ideal S₀, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧
          ∀ x : F, x ∈ V ↔ ∃ a b : S₀, b ∉ 𝔭 ∧ x * b = a) := by
  open Places in
  -- a transcendental element of `F`
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k F
  have hcard := hs.cardinalMk_eq_trdeg
  rw [hF] at hcard
  have hne : s.Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hcard]; exact one_ne_zero
  obtain ⟨a, ha⟩ := hne
  have hta : Transcendental k a := hs.1.transcendental ⟨a, ha⟩
  obtain ⟨S₀, -, hfg, hD, hfr, -⟩ := exists_model hF a hta
  refine ⟨S₀, hfg, hD, hfr, fun c hc => ?_, fun V _ hV hS => ?_⟩
  · by_cases htc : Transcendental k c
    · have htc' : Transcendental k c⁻¹ := by
        intro h; exact htc (IsAlgebraic.inv_iff.mp h)
      obtain ⟨S₁, hcS₁, -, hD₁, hfr₁, hV₁⟩ := exists_model hF c htc
      obtain ⟨S₂, hcS₂, -, hD₂, hfr₂, hV₂⟩ := exists_model hF c⁻¹ htc'
      have h₁ := finite_of_le S₁ ⟨c, hcS₁⟩ (fun h => hc (congrArg Subtype.val h))
      have h₂ := finite_of_le S₂ ⟨c⁻¹, hcS₂⟩
        (fun h => (inv_ne_zero hc) (congrArg Subtype.val h))
      refine (h₁.union h₂).subset ?_
      rintro V ⟨hk, hV, hcV⟩
      rcases V.mem_or_inv_mem c with h | h
      · have h' : c⁻¹ ∉ V := fun h' => hcV ⟨h, h'⟩
        exact Or.inl ⟨hV, hV₁ V hk h, h'⟩
      · have h' : c ∉ V := fun h' => hcV ⟨h', h⟩
        refine Or.inr ⟨hV, hV₂ V hk h, ?_⟩
        simpa using h'
    · have hac : IsAlgebraic k c := not_not.mp htc
      convert Set.finite_empty
      ext V
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hk, -, hcV⟩
      exact hcV ⟨mem_of_isIntegral V hk hac.isIntegral,
        mem_of_isIntegral V hk (IsAlgebraic.inv_iff.mpr hac).isIntegral⟩
  · obtain ⟨𝔭, h𝔭, hne, -, hiff⟩ := exists_prime_of_le S₀ V hV hS
    exact ⟨𝔭, h𝔭, hne, hiff⟩

end KLOS.FibresB

end
