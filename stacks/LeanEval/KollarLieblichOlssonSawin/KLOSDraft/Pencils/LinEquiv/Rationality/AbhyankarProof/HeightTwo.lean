module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Conic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import StacksFrontier.RingTheory.RegularRing.Defs

set_option maxSynthPendingDepth 3

/-!
# Abhyankar, step 2: reduction to a two-dimensional regular local ring (node N2)

`R` regular local is a UFD (Auslander–Buchsbaum; `IsRegularLocalRing.uniqueFactorizationMonoid`
in `StacksDraft.RingTheory.RegularLocalRing.UniqueFactorization`).  Write `t = a / b` in lowest terms;
`t, t⁻¹ ∉ R` means `a, b` are both non-units, so `(a, b)` is a proper ideal containing no
height-one prime (a height-one prime is `(π)` and `π ∣ a, b` is excluded by coprimality), and a prime
`p` minimal over `(a, b)` has height exactly `2` (Krull's height theorem).  `S = R_𝔭` is a regular
local ring (localization of a regular local ring is regular: Serre, available as
`IsRegularRing.isRegularLocalRing_of_isLocalization` for `IsRegularRing R`, which follows from
`IsLocalRing.isRegularRing_tfae`), of dimension `2`; and `t, t⁻¹ ∉ S` because `a, b ∈ 𝔭 S`.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

section Aux

variable {R : Type v} [CommRing R] [IsDomain R] [IsLocalRing R] [IsRegularLocalRing R]
  {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

/-- `t ∉ R`, `t⁻¹ ∉ R` gives a fraction `t = a / b` in lowest terms with `a, b` non-units. -/
theorem exists_coprime_fraction (t : K) (h1 : t ∉ Set.range (algebraMap R K))
    (h2 : t⁻¹ ∉ Set.range (algebraMap R K)) :
    ∃ a b : R, IsRelPrime a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ ¬ IsUnit a ∧ ¬ IsUnit b ∧
      t = algebraMap R K a / algebraMap R K b := by
  classical
  haveI : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have ht0 : t ≠ 0 := fun h => h1 ⟨0, by simp [h]⟩
  obtain ⟨a₀, b₀, hb₀, hab⟩ := IsFractionRing.div_surjective (A := R) t
  have hb₀' : b₀ ≠ 0 := nonZeroDivisors.ne_zero hb₀
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    apply ht0
    rw [← hab]
    simp
  obtain ⟨a, b, c, hrel, hca, hcb⟩ := UniqueFactorizationMonoid.exists_reduced_factors a₀ ha₀ b₀
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hca
    exact ha₀ hca.symm
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hcb
    exact hb₀' hcb.symm
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hca
    exact ha₀ hca.symm
  have hcK : algebraMap R K c ≠ 0 := (map_ne_zero_iff _ hinj).2 hc
  have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ hinj).2 hb
  have htab : t = algebraMap R K a / algebraMap R K b := by
    rw [← hab, ← hca, ← hcb, map_mul, map_mul]
    field_simp
  refine ⟨a, b, hrel, ha, hb, ?_, ?_, htab⟩
  · rintro ⟨u, rfl⟩
    refine h2 ⟨b * ↑u⁻¹, ?_⟩
    rw [htab, inv_div, map_mul, div_eq_mul_inv]
    congr 1
    apply (inv_eq_of_mul_eq_one_right _).symm
    rw [← map_mul, Units.mul_inv, map_one]
  · rintro ⟨u, rfl⟩
    refine h1 ⟨a * ↑u⁻¹, ?_⟩
    rw [htab, map_mul, div_eq_mul_inv]
    congr 1
    apply (inv_eq_of_mul_eq_one_right _).symm
    rw [← map_mul, Units.mul_inv, map_one]

/-- A prime minimal over a pair of relatively prime non-units of a regular local ring has height two. -/
theorem exists_height_two_prime (a b : R) (hrel : IsRelPrime a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (han : ¬ IsUnit a) (hbn : ¬ IsUnit b) :
    ∃ p : Ideal R, p.IsPrime ∧ p.height = 2 ∧ a ∈ p ∧ b ∈ p := by
  classical
  haveI : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
  let I : Ideal R := Ideal.span {a, b}
  have hIm : I ≤ maximalIdeal R := by
    refine Ideal.span_le.2 ?_
    rintro x (rfl | rfl)
    · exact (IsLocalRing.mem_maximalIdeal _).2 han
    · exact (IsLocalRing.mem_maximalIdeal _).2 hbn
  obtain ⟨p, hpmin, hpm⟩ := Ideal.exists_minimalPrimes_le hIm
  haveI hpprime : p.IsPrime := hpmin.1.1
  have haI : a ∈ p := hpmin.1.2 (Ideal.subset_span (by simp))
  have hbI : b ∈ p := hpmin.1.2 (Ideal.subset_span (by simp))
  have hp_le : p.height ≤ 2 := by
    have h := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I p hpmin
    refine h.trans ?_
    have h2 : Submodule.spanRank I ≤ 2 := by
      refine (Submodule.spanRank_span_le_card ({a, b} : Set R)).trans ?_
      refine (Cardinal.mk_insert_le).trans ?_
      rw [Cardinal.mk_singleton]
      norm_num
    simpa using Cardinal.toENat.monotone' h2
  have hp_ge : 2 ≤ p.height := by
    have hprod : (UniqueFactorizationMonoid.factors a).prod ∈ p := by
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod ha
      generalize (UniqueFactorizationMonoid.factors a).prod = P at hu ⊢
      have : P = a * ↑u⁻¹ := by rw [← hu]; simp
      rw [this]
      exact p.mul_mem_right _ haI
    obtain ⟨π, hπmem, hπp⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem hpprime _).1 hprod
    have hπprime : Prime π := UniqueFactorizationMonoid.prime_of_factor π hπmem
    have hπa : π ∣ a := UniqueFactorizationMonoid.dvd_of_mem_factors hπmem
    haveI : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπprime.ne_zero).2 hπprime
    have hle : Ideal.span {π} ≤ p := (Ideal.span_singleton_le_iff_mem p).2 hπp
    have hne : Ideal.span {π} ≠ p := by
      intro h
      have hbπ : π ∣ b := Ideal.mem_span_singleton.1 (h ▸ hbI)
      exact hπprime.not_unit (hrel hπa hbπ)
    have hlt : Ideal.span {π} < p := lt_of_le_of_ne hle hne
    have h0 : (⊥ : Ideal R) < Ideal.span {π} :=
      bot_lt_iff_ne_bot.2 (by simpa using hπprime.ne_zero)
    have hb1 := Ideal.height_strict_mono_of_isPrime h0
    have hb2 := Ideal.height_strict_mono_of_isPrime hlt
    rw [Ideal.height_bot] at hb1
    have h1' : 1 ≤ (Ideal.span {π}).height := Order.one_le_iff_pos.2 hb1
    have h2' := Order.add_one_le_of_lt hb2
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ (Ideal.span {π}).height + 1 := by gcongr
      _ ≤ p.height := h2'
  exact ⟨p, hpprime, le_antisymm hp_le hp_ge, haI, hbI⟩

/-- The localization of `R` at a prime `p` as a subring of `K`: it is local, regular if `R` is, of
dimension `ht p`, has fraction field `K`, and excludes `a / b` when `a, b ∈ p` are relatively prime. -/
theorem exists_subring_of_prime (p : Ideal R) [p.IsPrime] (hp2 : p.height = 2) (a b : R)
    (hrel : IsRelPrime a b) (ha : a ≠ 0) (hb : b ≠ 0) (haI : a ∈ p) (hbI : b ∈ p) :
    ∃ (S : Subring K) (_ : IsLocalRing S), IsRegularLocalRing S ∧ ringKrullDim S = 2 ∧
      (∀ z : K, ∃ x y : S, y ≠ 0 ∧ z * (y : K) = x) ∧ (∀ r : R, algebraMap R K r ∈ S) ∧
      algebraMap R K a / algebraMap R K b ∉ S ∧ algebraMap R K b / algebraMap R K a ∉ S := by
  classical
  haveI : UniqueFactorizationMonoid R := IsRegularLocalRing.uniqueFactorizationMonoid R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  haveI hRreg : IsRegularRing R :=
    ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).1 (inferInstance : IsRegularLocalRing R)
  haveI hregp : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularRing.isRegularLocalRing_of_isLocalization p _
  have hunit : ∀ y : p.primeCompl, IsUnit (algebraMap R K y) := fun y => by
    refine IsUnit.mk0 _ ((map_ne_zero_iff _ hinj).2 ?_)
    intro h
    exact y.2 (h ▸ p.zero_mem)
  let φ : Localization.AtPrime p →+* K := IsLocalization.lift hunit
  have hMle : p.primeCompl ≤ nonZeroDivisors R := by
    intro y hy
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rintro rfl
    exact hy p.zero_mem
  have hφinj : Function.Injective φ := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    constructor
    · intro h
      exact congrArg _ (IsLocalization.injective (Localization.AtPrime p) hMle h)
    · intro h
      exact congrArg _ (hinj h)
  let S : Subring K := φ.range
  let e : Localization.AtPrime p ≃+* S :=
    RingEquiv.ofBijective φ.rangeRestrict ⟨fun x y h => hφinj (by simpa using congrArg Subtype.val h),
      φ.rangeRestrict_surjective⟩
  haveI : IsLocalRing S := RingEquiv.isLocalRing e
  haveI : IsRegularLocalRing S := IsRegularLocalRing.of_ringEquiv e
  have hRS : ∀ r : R, algebraMap R K r ∈ S := fun r =>
    ⟨algebraMap R (Localization.AtPrime p) r, by simp [φ]⟩
  have key : ∀ x y : R, IsRelPrime x y → y ≠ 0 → y ∈ p →
      algebraMap R K x / algebraMap R K y ∉ S := by
    intro x y hxy hy0 hyp hmem
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    have h := (IsLocalization.lift_mk'_spec hunit r _ s).1 hz
    have hyK : algebraMap R K y ≠ 0 := (map_ne_zero_iff _ hinj).2 hy0
    have h' : algebraMap R K (r * y) = algebraMap R K (s * x) := by
      rw [map_mul, map_mul, h]
      field_simp
    have h'' : r * y = s * x := hinj h'
    have hdvd : y ∣ s * x := ⟨r, by rw [← h'']; ring⟩
    have hys : y ∣ s := hxy.symm.dvd_of_dvd_mul_right hdvd
    exact s.2 (by obtain ⟨q, hq⟩ := hys; rw [hq]; exact p.mul_mem_right _ hyp)
  refine ⟨S, inferInstance, inferInstance, ?_, ?_, hRS, ?_, ?_⟩
  · rw [← ringKrullDim_eq_of_ringEquiv e, IsLocalization.AtPrime.ringKrullDim_eq_height p, hp2]
    rfl
  · intro z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hy0 : algebraMap R K y ≠ 0 := (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hy)
    refine ⟨⟨_, hRS x⟩, ⟨_, hRS y⟩, ?_, ?_⟩
    · intro h
      exact hy0 (congrArg Subtype.val h)
    · show algebraMap R K x / algebraMap R K y * algebraMap R K y = algebraMap R K x
      exact div_mul_cancel₀ _ hy0
  · exact key a b hrel hb hbI
  · exact key b a hrel.symm ha haI

end Aux

/-- **N2.** Reduction to dimension two.  Given a regular local domain `R` with fraction field `K` and
`t ∈ K` with `t ∉ R`, `t⁻¹ ∉ R`, there is a *two-dimensional regular local subring* `S ⊆ K` (the
localization of `R` at a height-two prime, viewed inside `K`) with the same fraction field, still having
`t, t⁻¹ ∉ S`, and containing `k`.
The residue field of `S` is `κ(𝔭)`, a finitely generated field over `k` of positive transcendence
degree in general (this is why the next steps allow an arbitrary residue field). -/
theorem exists_regular_dim_two {k : Type u} [Field k] {R : Type v} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsRegularLocalRing R] [Algebra k R]
    {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K]
    [IsScalarTower k R K] (t : K) (h1 : t ∉ Set.range (algebraMap R K))
    (h2 : t⁻¹ ∉ Set.range (algebraMap R K)) :
    ∃ (S : Subring K) (_ : IsLocalRing S), IsRegularLocalRing S ∧ ringKrullDim S = 2 ∧
      (∀ z : K, ∃ a b : S, b ≠ 0 ∧ z * (b : K) = a) ∧ (∀ c : k, algebraMap k K c ∈ S) ∧
      t ∉ S ∧ t⁻¹ ∉ S := by
  obtain ⟨a, b, hrel, ha, hb, han, hbn, htab⟩ := exists_coprime_fraction t h1 h2
  obtain ⟨p, hpprime, hp2, haI, hbI⟩ := exists_height_two_prime a b hrel ha hb han hbn
  obtain ⟨S, hloc, hreg, hdim, hfrac, hRS, hS1, hS2⟩ :=
    exists_subring_of_prime (K := K) p hp2 a b hrel ha hb haI hbI
  refine ⟨S, hloc, hreg, hdim, hfrac, fun c => ?_, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply k R K]
    exact hRS _
  · rw [htab]; exact hS1
  · rw [htab, inv_div]; exact hS2

end KLOS.Abh

end
