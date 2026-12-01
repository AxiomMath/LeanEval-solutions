module

public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Valuation.LocalSubring

set_option maxSynthPendingDepth 3

/-!
# Dedekind domains with a unique place: algebraic core

Algebraic core of the non-composite case in the proof that a pencil is a pair. Over a Dedekind
domain `S` with fraction field `L`, membership in a prime `v` is read off from the valuation, and
every element of the valuation ring at `v` is a fraction with denominator outside `v`. If `L / K`
has a unique place over the uniformizer `π` of a DVR `R`, with residue extension trivial, then
`[L : K] = 1`.

## Main results
* `KLOS.NicePencil.IsPairProof.AlgCore.mem_iff_valuation_lt_one` : `x ∈ v.asIdeal` iff its valuation is `< 1`.
* `KLOS.NicePencil.IsPairProof.AlgCore.exists_frac_of_mem_atPrime` : elements of the valuation ring at `v`
  are fractions with denominator outside `v`.
* `KLOS.NicePencil.IsPairProof.AlgCore.integral_mem` : integral elements lie in every valuation ring over `R`.
* `KLOS.NicePencil.IsPairProof.AlgCore.finrank_eq_one_of_unique_place` : uniqueness of the place plus trivial
  residue extension force `finrank K L = 1`.
-/

@[expose] public noncomputable section

open IsDedekindDomain

namespace KLOS.NicePencil.IsPairProof.AlgCore

section AtPrime

variable {S L : Type*} [CommRing S] [IsDedekindDomain S] [Field L] [Algebra S L]
  [IsFractionRing S L] (v : HeightOneSpectrum S)

/-- The valuation subring `S_v` contains `S`. -/
theorem mem_atPrime_of_mem (x : S) :
    algebraMap S L x ∈ HeightOneSpectrum.valuationSubringAtPrime L v :=
  ⟨x, 1, (v.asIdeal.primeCompl).one_mem, by simp⟩

/-- An element of `S` lies in `v` iff its valuation in `S_v` is `< 1`. -/
theorem mem_iff_valuation_lt_one (x : S) :
    x ∈ v.asIdeal ↔
      (HeightOneSpectrum.valuationSubringAtPrime L v).valuation (algebraMap S L x) < 1 := by
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff
    (HeightOneSpectrum.valuationSubringAtPrime L v) v.asIdeal x,
    ValuationSubring.valuation_lt_one_iff]
  rfl

/-- Elements of `S_v` are fractions with denominator outside `v`. -/
theorem exists_frac_of_mem_atPrime (y : L)
    (hy : y ∈ HeightOneSpectrum.valuationSubringAtPrime L v) :
    ∃ a b : S, b ∉ v.asIdeal ∧ y * algebraMap S L b = algebraMap S L a := by
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj v.asIdeal.primeCompl
    (⟨y, hy⟩ : HeightOneSpectrum.valuationSubringAtPrime L v)
  refine ⟨a, b, b.2, ?_⟩
  exact congrArg Subtype.val h

end AtPrime

section Main

variable {R K L S : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Field L]
  [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [CommRing S] [Algebra S L] [Algebra R S] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [IsDomain S]

/-- Integral elements lie in every valuation subring containing the base ring. -/
theorem integral_mem (W : ValuationSubring L) (hWR : ∀ r : R, algebraMap R L r ∈ W) (s : S) :
    algebraMap S L s ∈ W := by
  classical
  letI : Algebra R W := ((algebraMap R L).codRestrict W.toSubring hWR).toAlgebra
  haveI : IsScalarTower R W L := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  have hint : IsIntegral R (algebraMap S L s) := (IsIntegralClosure.isIntegral R L s).algebraMap
  have h2 : IsIntegral W (algebraMap S L s) := hint.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := L)).1 h2
  rw [← hy]
  exact y.2

theorem finrank_eq_one_of_unique_place (π : R) (hπ0 : π ≠ 0) (hmax : (Ideal.span {π}).IsMaximal)
    (W : ValuationSubring L) (hWR : ∀ r : R, algebraMap R L r ∈ W)
    (hπ : W.valuation (algebraMap R L π) < 1)
    (hunif : ∀ z : L, W.valuation z < 1 → W.valuation z ≤ W.valuation (algebraMap R L π))
    (hres : ∀ s : S, ∃ r : R, W.valuation (algebraMap S L s - algebraMap R L r) < 1)
    (huniq : ∀ W' : ValuationSubring L, (∀ r : R, algebraMap R L r ∈ W') →
      W'.valuation (algebraMap R L π) < 1 → W' = W) :
    Module.finrank K L = 1 := by
  haveI : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R K L S
  haveI : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  haveI : Module.Finite R S := IsIntegralClosure.finite R K L S
  set u : S := algebraMap R S π with hu_def
  have hu_eq : algebraMap S L u = algebraMap R L π := (IsScalarTower.algebraMap_apply R S L π).symm
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  have hinjS : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  have hu_ne : u ≠ 0 := by
    intro h
    apply hπ0
    apply hinj
    rw [← hu_eq, h]
    simp
  have hV : ∀ v : HeightOneSpectrum S, u ∈ v.asIdeal →
      HeightOneSpectrum.valuationSubringAtPrime L v = W := by
    intro v hv
    apply huniq
    · intro r
      rw [IsScalarTower.algebraMap_apply R S L]
      exact mem_atPrime_of_mem v _
    · rw [← hu_eq]; exact (mem_iff_valuation_lt_one v u).1 hv
  have hSW := integral_mem (S := S) W hWR
  have hex : ∃ v : HeightOneSpectrum S, u ∈ v.asIdeal := by
    have hnu : ¬ IsUnit u := by
      rintro ⟨⟨u0, c, h1, h2⟩, rfl⟩
      have h3 : algebraMap R L π * algebraMap S L c = 1 := by
        rw [← hu_eq, ← map_mul]; simpa using congrArg (algebraMap S L) h1
      have h4 : W.valuation (algebraMap R L π) * W.valuation (algebraMap S L c) = 1 := by
        rw [← map_mul, h3, map_one]
      have h5 : W.valuation (algebraMap S L c) ≤ 1 :=
        (ValuationSubring.valuation_le_one_iff _ _).2 (hSW c)
      have h6 : W.valuation (algebraMap R L π) * W.valuation (algebraMap S L c) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right' h5) hπ
      exact absurd h4 h6.ne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {u})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have huM : u ∈ M := hle (Ideal.mem_span_singleton_self u)
    refine ⟨⟨M, hM.isPrime, ?_⟩, huM⟩
    rintro rfl
    exact hu_ne (by simpa using huM)
  obtain ⟨P, hP⟩ := hex
  have hPuniq : ∀ M : Ideal S, M.IsMaximal → u ∈ M → M = P.asIdeal := by
    intro M hM huM
    have hne : M ≠ ⊥ := by rintro rfl; exact hu_ne (by simpa using huM)
    let w : HeightOneSpectrum S := ⟨M, hM.isPrime, hne⟩
    have hw : w = P := by
      apply HeightOneSpectrum.valuationSubring_valuation_injective (K := L)
      simp only
      rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
        ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
        hV w huM, hV P hP]
    exact congrArg HeightOneSpectrum.asIdeal hw
  have hcop : ∀ b : S, b ∉ P.asIdeal → ∃ c t : S, b * c = 1 + u * t := by
    intro b hb
    by_cases htop : Ideal.span {b, u} = ⊤
    · have h1 : (1 : S) ∈ Ideal.span {b, u} := htop ▸ Submodule.mem_top
      obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 h1
      exact ⟨a, -c, by linear_combination hac⟩
    · obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ htop
      have huM : u ∈ M := hle (Ideal.subset_span (by simp))
      have hbM : b ∈ M := hle (Ideal.subset_span (by simp))
      exact absurd (hPuniq M hM huM ▸ hbM) hb
  have hPW : HeightOneSpectrum.valuationSubringAtPrime L P = W := hV P hP
  have hPlt : ∀ x : S, x ∈ P.asIdeal ↔ W.valuation (algebraMap S L x) < 1 := by
    intro x
    rw [← hPW]
    exact mem_iff_valuation_lt_one P x
  have hPspan : P.asIdeal = Ideal.span {u} := by
    apply le_antisymm
    · intro x hx
      have hxlt := (hPlt x).1 hx
      have hπL : algebraMap R L π ≠ 0 := fun h => hπ0 (hinj (by simpa using h))
      have hy : (algebraMap S L x / algebraMap R L π) ∈ W := by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2 (by simpa using hπL))).2 (hunif _ hxlt)
      rw [← hPW] at hy
      obtain ⟨a, b, hb, hab⟩ := exists_frac_of_mem_atPrime P _ hy
      have hxb : x * b = u * a := by
        apply hinjS
        rw [map_mul, map_mul, hu_eq, ← hab]
        field_simp
      obtain ⟨c, t, hct⟩ := hcop b hb
      rw [Ideal.mem_span_singleton']
      refine ⟨a * c - x * t, ?_⟩
      linear_combination (-c) * hxb + x * hct
    · rw [Ideal.span_le]; simpa using hP
  have hmap : Ideal.map (algebraMap R S) (Ideal.span {π}) = P.asIdeal := by
    rw [hPspan, Ideal.map_span, Set.image_singleton]
  haveI := hmax
  have hrank := Ideal.finrank_quotient_map (Ideal.span {π}) (S := S) K L
  have hle : Module.finrank (R ⧸ Ideal.span {π})
      (S ⧸ Ideal.map (algebraMap R S) (Ideal.span {π})) ≤ 1 := by
    apply finrank_le_one (1 : S ⧸ Ideal.map (algebraMap R S) (Ideal.span {π}))
    intro w
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨r, hr⟩ := hres s
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_quotient_map_quotient,
      eq_comm, Ideal.Quotient.eq]
    rw [hmap, hPlt, map_sub, ← IsScalarTower.algebraMap_apply R S L]
    exact hr
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  omega

end Main

end KLOS.NicePencil.IsPairProof.AlgCore

end
