module

public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
public import Mathlib.RingTheory.Smooth.Locus

set_option maxSynthPendingDepth 3

/-!
# Spreading out smoothness of relative dimension `n` from the generic fibre

Ring-level core: if `B` is a finitely presented algebra over a domain `A` with fraction field `F`
and the generic fibre `F ⊗[A] B` is locally standard smooth of relative dimension `n` over `F`,
then `A ⟶ B_b` is standard smooth of relative dimension `n` for some `b` outside any prime `q` of
`B` lying over `0`.
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Lsim

/-- Smoothness at a prime over `0` from smoothness of the generic fibre. -/
lemma isSmoothAt_of_fiber
    {A R F : Type u} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [Field F] [Algebra A F] [IsFractionRing A F] [Algebra.Smooth F (F ⊗[A] R)]
    (r : Ideal R) [r.IsPrime] (hr : r.comap (algebraMap A R) = ⊥) :
    Algebra.IsSmoothAt A r := by
  classical
  let M' := Algebra.algebraMapSubmonoid R (nonZeroDivisors A)
  letI : Algebra R (F ⊗[A] R) := Algebra.TensorProduct.rightAlgebra
  haveI : IsScalarTower A R (F ⊗[A] R) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul']
  haveI hloc : IsLocalization M' (F ⊗[A] R) :=
    IsLocalization.tensorRight (S := R) F (nonZeroDivisors A)
  have hdisj : Disjoint (M' : Set R) r := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ h
    have : a ∈ (r.comap (algebraMap A R)) := h
    rw [hr] at this
    have h0 : a = 0 := by simpa using this
    exact nonZeroDivisors.ne_zero ha h0
  haveI hQ : (r.map (algebraMap R (F ⊗[A] R))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M' _ r ‹_› hdisj
  have hc : (r.map (algebraMap R (F ⊗[A] R))).under R = r :=
    IsLocalization.under_map_of_isPrime_disjoint M' _ ‹r.IsPrime› hdisj
  let T := Localization.AtPrime (r.map (algebraMap R (F ⊗[A] R)))
  haveI : IsLocalization r.primeCompl T := by
    have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M'
      T (r.map (algebraMap R (F ⊗[A] R)))
    have key : ∀ (p : Ideal R) (hp : p.IsPrime), p = r →
        IsLocalization p.primeCompl T → IsLocalization r.primeCompl T := by
      rintro p hp rfl h; exact h
    exact key _ _ hc this
  let e := IsLocalization.algEquiv r.primeCompl (Localization.AtPrime r) T
  haveI : Algebra.FormallySmooth A F := Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A)
  haveI : Algebra.FormallySmooth (F ⊗[A] R) T :=
    Algebra.FormallySmooth.of_isLocalization (r.map (algebraMap R (F ⊗[A] R))).primeCompl
  haveI : Algebra.FormallySmooth F T := Algebra.FormallySmooth.comp F (F ⊗[A] R) T
  haveI : Algebra.FormallySmooth A T := Algebra.FormallySmooth.comp A F T
  exact (Algebra.FormallySmooth.iff_of_equiv (e.restrictScalars A)).mpr this

/-- Every element of `F ⊗[A] B` is, up to a unit, of the form `1 ⊗ b`. -/
lemma tensor_exists_assoc
    {A B F : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Field F] [Algebra A F] [IsFractionRing A F] (t : F ⊗[A] B) :
    ∃ (b : B) (u : F ⊗[A] B), IsUnit u ∧ t * u = (1 : F) ⊗ₜ[A] b := by
  classical
  let M' := Algebra.algebraMapSubmonoid B (nonZeroDivisors A)
  letI : Algebra B (F ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  haveI hloc : IsLocalization M' (F ⊗[A] B) :=
    IsLocalization.tensorRight (S := B) F (nonZeroDivisors A)
  obtain ⟨⟨b, m⟩, h⟩ := IsLocalization.surj M' t
  exact ⟨b, algebraMap B (F ⊗[A] B) m, IsLocalization.map_units (F ⊗[A] B) m, h⟩

/-- A prime of `B` over `0` extends to a prime of `F ⊗[A] B` over it. -/
lemma exists_prime_tensor
    {A B F : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Field F] [Algebra A F] [IsFractionRing A F]
    (r : Ideal B) [r.IsPrime] (hr : r.comap (algebraMap A B) = ⊥) :
    ∃ Q : Ideal (F ⊗[A] B), Q.IsPrime ∧ ∀ x : B, (1 : F) ⊗ₜ[A] x ∈ Q ↔ x ∈ r := by
  classical
  let M' := Algebra.algebraMapSubmonoid B (nonZeroDivisors A)
  letI : Algebra B (F ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  haveI hloc : IsLocalization M' (F ⊗[A] B) :=
    IsLocalization.tensorRight (S := B) F (nonZeroDivisors A)
  have hdisj : Disjoint (M' : Set B) r := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ h
    have : a ∈ (r.comap (algebraMap A B)) := h
    rw [hr] at this
    have h0 : a = 0 := by simpa using this
    exact nonZeroDivisors.ne_zero ha h0
  have hQ : (r.map (algebraMap B (F ⊗[A] B))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M' _ r ‹_› hdisj
  have hc : (r.map (algebraMap B (F ⊗[A] B))).under B = r :=
    IsLocalization.under_map_of_isPrime_disjoint M' _ ‹r.IsPrime› hdisj
  refine ⟨_, hQ, fun x => ?_⟩
  have : x ∈ (r.map (algebraMap B (F ⊗[A] B))).under B ↔ x ∈ r := by rw [hc]
  exact this

/-- A prime of `R` over `0` extends to a prime of `F ⊗[A] R` not containing `1 ⊗ d` for `d ∉ r`. -/
lemma nontrivial_tensor_away
    {A R F : Type u} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [Field F] [Algebra A F] [IsFractionRing A F]
    (r : Ideal R) [r.IsPrime] (hr : r.comap (algebraMap A R) = ⊥) (d : R) (hd : d ∉ r) :
    Nontrivial (Localization.Away ((1 : F) ⊗ₜ[A] d)) := by
  obtain ⟨Q, hQ, hQx⟩ := exists_prime_tensor (F := F) r hr
  have hx : (1 : F) ⊗ₜ[A] d ∉ Q := by rwa [hQx]
  let T := Localization.AtPrime Q
  have hu : IsUnit (algebraMap (F ⊗[A] R) T ((1 : F) ⊗ₜ[A] d)) :=
    IsLocalization.map_units T (⟨(1 : F) ⊗ₜ[A] d, hx⟩ : Q.primeCompl)
  exact (IsLocalization.Away.lift (S := Localization.Away ((1 : F) ⊗ₜ[A] d))
    ((1 : F) ⊗ₜ[A] d) hu).domain_nontrivial

/-- The key step: standard smoothness of the generic fibre of `R` spreads to a neighbourhood of a
prime over `0`. -/
lemma exists_away_of_global_fiber
    {A R F : Type u} [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [Algebra.FinitePresentation A R]
    [Field F] [Algebra A F] [IsFractionRing A F] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n F (F ⊗[A] R)]
    (r : Ideal R) [r.IsPrime] (hr : r.comap (algebraMap A R) = ⊥) :
    ∃ d : R, d ∉ r ∧ Algebra.IsStandardSmoothOfRelativeDimension n A (Localization.Away d) := by
  haveI : Algebra.IsStandardSmooth F (F ⊗[A] R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  haveI : Algebra.Smooth F (F ⊗[A] R) := inferInstance
  haveI := isSmoothAt_of_fiber (F := F) r hr
  obtain ⟨d, hd, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth A r
  refine ⟨d, hd, ?_⟩
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := hstd
  haveI hm : Algebra.IsStandardSmoothOfRelativeDimension P.dimension A (Localization.Away d) :=
    P.isStandardSmoothOfRelativeDimension rfl
  suffices h : P.dimension = n by rwa [h] at hm
  let e := IsLocalization.Away.tensorProductEquivTMulRight A F d (Localization.Away d)
  haveI : Nontrivial (Localization.Away ((1 : F) ⊗ₜ[A] d)) :=
    nontrivial_tensor_away r hr d hd
  haveI : Nontrivial (F ⊗[A] Localization.Away d) := e.toEquiv.nontrivial
  haveI : Algebra.IsStandardSmoothOfRelativeDimension 0 (F ⊗[A] R)
      (Localization.Away ((1 : F) ⊗ₜ[A] d)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away ((1 : F) ⊗ₜ[A] d)
  haveI : Algebra.IsStandardSmoothOfRelativeDimension (0 + n) F
      (Localization.Away ((1 : F) ⊗ₜ[A] d)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans (n := n) (m := 0) (R := F) (S := F ⊗[A] R)
      (T := Localization.Away ((1 : F) ⊗ₜ[A] d))
  haveI h1 : Algebra.IsStandardSmoothOfRelativeDimension (0 + n) F (F ⊗[A] Localization.Away d) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 0 + n) e.symm
  have r1 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := F) (S := F ⊗[A] Localization.Away d) (0 + n)
  have r2 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := F) (S := F ⊗[A] Localization.Away d) P.dimension
  have := r2.symm.trans r1
  simpa using (by exact_mod_cast this : P.dimension = 0 + n)

/-- **Spreading out from the generic fibre.** -/
theorem exists_isStandardSmoothOfRelativeDimension_away_of_fiber
    {A B F : Type u} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Algebra.FinitePresentation A B] [Field F] [Algebra A F] [IsFractionRing A F] (n : ℕ)
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap F (F ⊗[A] B)))
    (q : Ideal B) [q.IsPrime] (hq : q.comap (algebraMap A B) = ⊥) :
    ∃ b : B, b ∉ q ∧ Algebra.IsStandardSmoothOfRelativeDimension n A (Localization.Away b) := by
  classical
  obtain ⟨Q, hQ, hQx⟩ := exists_prime_tensor (F := F) q hq
  obtain ⟨s, hs, hP⟩ := h
  obtain ⟨t, hts, htQ⟩ : ∃ t ∈ s, t ∉ Q := by
    by_contra hcon
    push Not at hcon
    exact hQ.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr hcon))
  have ht : Algebra.IsStandardSmoothOfRelativeDimension n F (Localization.Away t) := by
    rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap,
      IsScalarTower.algebraMap_eq F (F ⊗[A] B) (Localization.Away t)]
    exact hP t hts
  obtain ⟨b₀, u, hu, htu⟩ := tensor_exists_assoc (F := F) (A := A) t
  have hb₀ : b₀ ∉ q := by
    rw [← hQx]
    intro hmem
    apply htQ
    have : t * u ∈ Q := by rw [htu]; exact hmem
    rcases hQ.mem_or_mem this with h1 | h1
    · exact h1
    · exact absurd (hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 hu)) (by simp)
  have hassoc : Associated t ((1 : F) ⊗ₜ[A] b₀) := ⟨hu.unit, by simpa using htu⟩
  let B' := Localization.Away b₀
  let r : Ideal B' := q.map (algebraMap B B')
  have hdisj : Disjoint (Submonoid.powers b₀ : Set B) q := by
    rw [Ideal.disjoint_powers_iff_notMem_of_isPrime]; exact hb₀
  haveI hr : r.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers b₀) B' q ‹_› hdisj
  have hrc : r.under B = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers b₀) B' ‹q.IsPrime› hdisj
  haveI : Algebra.FinitePresentation A B' := Algebra.FinitePresentation.trans A B B'
  have hrA : r.comap (algebraMap A B') = ⊥ := by
    rw [IsScalarTower.algebraMap_eq A B B', ← Ideal.comap_comap]
    exact (congrArg (fun I => I.comap (algebraMap A B)) hrc).trans hq
  haveI hfib : Algebra.IsStandardSmoothOfRelativeDimension n F (F ⊗[A] B') := by
    let e1 := IsLocalization.Away.tensorProductEquivTMulRight A F b₀ B'
    haveI : IsLocalization.Away ((1 : F) ⊗ₜ[A] b₀) (Localization.Away t) :=
      (IsLocalization.Away.iff_of_associated hassoc).mp inferInstance
    let e2 := (IsLocalization.algEquiv (Submonoid.powers ((1 : F) ⊗ₜ[A] b₀))
      (Localization.Away t) (Localization.Away ((1 : F) ⊗ₜ[A] b₀))).restrictScalars F
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := n) (e2.trans e1.symm)
  obtain ⟨d, hd, hdstd⟩ := exists_away_of_global_fiber (F := F) n r hrA
  obtain ⟨⟨x, m⟩, hx⟩ := IsLocalization.surj (Submonoid.powers b₀) d
  have hxu : IsUnit (algebraMap B B' (m : B)) := IsLocalization.map_units B' m
  replace hx : d * algebraMap B B' (m : B) = algebraMap B B' x := hx
  have hassoc' : Associated (algebraMap B B' x) d :=
    Associated.symm (show Associated d (algebraMap B B' x) from ⟨hxu.unit, hx⟩)
  haveI : IsLocalization.Away (b₀ * x) (Localization.Away d) :=
    IsLocalization.Away.mul_of_associated (S := B') b₀ x d hassoc'
  have hxq : x ∉ q := by
    intro hxq
    have h1 : algebraMap B B' x ∈ r := Ideal.mem_map_of_mem _ hxq
    rw [← hx] at h1
    exact hd ((Ideal.mul_unit_mem_iff_mem r hxu).mp h1)
  refine ⟨b₀ * x, fun hmem => ?_, ?_⟩
  · rcases ‹q.IsPrime›.mem_or_mem hmem with h1 | h1
    · exact hb₀ h1
    · exact hxq h1
  · let e3 := (IsLocalization.algEquiv (Submonoid.powers (b₀ * x))
      (Localization.Away (b₀ * x)) (Localization.Away d)).restrictScalars A
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := n) e3.symm

end KLOS.Lsim

end
