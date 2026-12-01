module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

set_option maxSynthPendingDepth 3

/-!
# Transcendental elements become non-units after a shift

Part of leaf 1 of the splitting argument. If `t` is transcendental over an infinite field `k` in
a finitely generated `k`-domain `R`, then some `t - c` with `c ∈ k` is a non-unit of `R`. The proof
uses that the set of closed points `X - c` of `Spec k[X]` satisfies a generic-point criterion for
constructible sets (`GenQ`, `genQ_open`, `genQ_constructible`).

## Main results
* `KLOS.Split.L1.evPt` : the closed point `X - c` of `Spec k[X]`.
* `KLOS.Split.L1.GenQ` : for all but finitely many `c`, `evPt c ∈ s` iff the generic point lies in `s`.
* `KLOS.Split.L1.genQ_constructible` : constructible sets satisfy `GenQ`.
* `KLOS.Split.L1.exists_nonunit_sub_algebraMap` : the non-unit statement above.
-/

@[expose] public noncomputable section

open Polynomial Topology

namespace KLOS.Split.L1

/-- The closed point `X - c` of `Spec k[X]`. -/
def evPt (k : Type*) [Field k] (c : k) : PrimeSpectrum k[X] :=
  ⟨RingHom.ker (Polynomial.evalRingHom c), RingHom.ker_isPrime _⟩

/-- Property: membership of the closed points `evPt c` agrees with that of the generic point,
for all but finitely many `c`. -/
def GenQ (k : Type*) [Field k] (s : Set (PrimeSpectrum k[X])) : Prop :=
  ∃ F : Set k, F.Finite ∧ ∀ c ∉ F, (evPt k c ∈ s ↔ (⊥ : PrimeSpectrum k[X]) ∈ s)

lemma genQ_open {k : Type*} [Field k] {U : Set (PrimeSpectrum k[X])} (hU : IsOpen U) :
    GenQ k U := by
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff U).1 hU
  by_cases h : ∃ f ∈ s, f ≠ 0
  · obtain ⟨f, hfs, hf0⟩ := h
    classical
    refine ⟨(f.roots.toFinset : Set k), Finset.finite_toSet _, fun c hc => ?_⟩
    have h1 : (⊥ : PrimeSpectrum k[X]) ∈ U := by
      have : (⊥ : PrimeSpectrum k[X]) ∉ Uᶜ := by
        rw [hs, PrimeSpectrum.mem_zeroLocus]
        intro hsub
        exact hf0 (hsub hfs)
      simpa using this
    have h2 : evPt k c ∈ U := by
      have : evPt k c ∉ Uᶜ := by
        rw [hs, PrimeSpectrum.mem_zeroLocus]
        intro hsub
        have := hsub hfs
        change f ∈ RingHom.ker (Polynomial.evalRingHom c) at this
        rw [RingHom.mem_ker] at this
        apply hc
        simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf0, IsRoot.def]
        simpa using this
      simpa using this
    exact ⟨fun _ => h1, fun _ => h2⟩
  · push Not at h
    have hU0 : U = ∅ := by
      have : Uᶜ = Set.univ := by
        rw [hs]
        ext p
        simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_univ, iff_true]
        intro f hf
        rw [h f hf]; exact p.asIdeal.zero_mem
      simpa using this
    exact ⟨∅, Set.finite_empty, fun c _ => by simp [hU0]⟩

lemma genQ_constructible {k : Type*} [Field k] {s : Set (PrimeSpectrum k[X])}
    (hs : IsConstructible s) : GenQ k s := by
  let L : BooleanSubalgebra (Set (PrimeSpectrum k[X])) :=
    { carrier := {s | GenQ k s}
      supClosed' := by
        rintro a ⟨F, hF, ha⟩ b ⟨G, hG, hb⟩
        refine ⟨F ∪ G, hF.union hG, fun c hc => ?_⟩
        simp only [Set.mem_union, not_or] at hc
        change (_ ∈ a ∪ b ↔ _ ∈ a ∪ b)
        simp only [Set.mem_union, ha c hc.1, hb c hc.2]
      infClosed' := by
        rintro a ⟨F, hF, ha⟩ b ⟨G, hG, hb⟩
        refine ⟨F ∪ G, hF.union hG, fun c hc => ?_⟩
        simp only [Set.mem_union, not_or] at hc
        change (_ ∈ a ∩ b ↔ _ ∈ a ∩ b)
        simp only [Set.mem_inter_iff, ha c hc.1, hb c hc.2]
      compl_mem' := by
        rintro a ⟨F, hF, ha⟩
        exact ⟨F, hF, fun c hc => by simp only [Set.mem_compl_iff, ha c hc]⟩
      bot_mem' := ⟨∅, Set.finite_empty, fun c _ => by simp⟩ }
  have : BooleanSubalgebra.closure {U : Set (PrimeSpectrum k[X]) | IsOpen U ∧ IsRetrocompact U}
      ≤ L := by
    rw [BooleanSubalgebra.closure_le]
    intro U hU
    exact genQ_open hU.1
  exact this hs

theorem exists_nonunit_sub_algebraMap {k R : Type*} [Field k] [Infinite k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] (t : R) (ht : Transcendental k t) :
    ∃ c : k, ¬ IsUnit (t - algebraMap k R c) := by
  let f : k[X] →+* R := (Polynomial.aeval (R := k) t).toRingHom
  have hfp : f.FinitePresentation := by
    letI : Algebra k[X] R := f.toAlgebra
    haveI : IsScalarTower k k[X] R := IsScalarTower.of_algebraMap_eq (fun x => by simp [f, RingHom.algebraMap_toAlgebra])
    have h2 : Algebra.FiniteType k[X] R := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] R
    exact RingHom.FinitePresentation.of_finiteType.mp h2
  have hc := PrimeSpectrum.isConstructible_range_comap hfp
  obtain ⟨F, hF, hFp⟩ := genQ_constructible hc
  obtain ⟨c, hcF⟩ := (hF.infinite_compl).nonempty
  have hbot : (⊥ : PrimeSpectrum k[X]) ∈ Set.range (PrimeSpectrum.comap f) := by
    refine ⟨⊥, ?_⟩
    ext1
    simp only [PrimeSpectrum.comap_asIdeal]
    show Ideal.comap f ⊥ = ⊥
    rw [← RingHom.ker_eq_comap_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro p hp
    have : Function.Injective (Polynomial.aeval (R := k) t) :=
      transcendental_iff_injective.1 ht
    exact this (by simpa [f] using hp)
  obtain ⟨q, hq⟩ := (hFp c hcF).2 hbot
  refine ⟨c, fun hu => q.2.ne_top ?_⟩
  have hmem : (X - C c : k[X]) ∈ (evPt k c).asIdeal := by
    change (X - C c : k[X]) ∈ RingHom.ker (Polynomial.evalRingHom c)
    simp
  rw [← hq] at hmem
  have : f (X - C c) ∈ q.asIdeal := hmem
  have h2 : f (X - C c) = t - algebraMap k R c := by simp [f]
  rw [h2] at this
  exact (Ideal.eq_top_of_isUnit_mem _ this hu)

end KLOS.Split.L1
