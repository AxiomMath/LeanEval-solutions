module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.RatFunc.Basic

set_option maxSynthPendingDepth 3

/-!
# Primitive element of `Frac B / K(t)` inside `B`, and the conductor
-/

@[expose] public noncomputable section

open Polynomial IntermediateField

namespace KLOS.Lsim

section Generic

variable {A B F L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
  [Algebra A B] [Module.Finite A B] [Field F] [Algebra A F] [IsFractionRing A F] [Field L]
  [Algebra B L] [IsFractionRing B L] [Algebra A L] [IsScalarTower A B L] [Algebra F L]
  [IsScalarTower A F L]

omit [IsIntegrallyClosed A] in
theorem isLocalization_of_finite (hinj : Function.Injective (algebraMap A B)) :
    IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) L where
  map_units := by
    rintro ⟨_, a, ha, rfl⟩
    have h0 : algebraMap A B a ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero ha (hinj (by simpa using h))
    exact IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective B L)).2 h0)
  surj z := by
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hint : IsIntegral A c := Algebra.IsIntegral.isIntegral c
    obtain ⟨r, hr, s, hs⟩ := hint.isAlgebraic.exists_nonzero_dvd hc
    have hr' : algebraMap A B r ∈ Algebra.algebraMapSubmonoid B (nonZeroDivisors A) :=
      ⟨r, mem_nonZeroDivisors_of_ne_zero hr, rfl⟩
    refine ⟨(b * s, ⟨_, hr'⟩), ?_⟩
    have hcL : algebraMap B L c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hc0
    simp only
    rw [hs, map_mul, map_mul]
    field_simp
  exists_of_eq {x y} h := ⟨1, by simpa using IsFractionRing.injective B L h⟩


include L in
theorem stein_generic [CharZero F] (hinj : Function.Injective (algebraMap A B))
    (hns : ¬ Function.Surjective (algebraMap A B)) :
    ∃ (θ : B) (g : A[X]), g.Monic ∧ aeval θ g = 0 ∧ (∀ p : A[X], aeval θ p = 0 → g ∣ p) ∧
      2 ≤ g.natDegree ∧ Irreducible (g.map (algebraMap A F)) ∧
      ∃ d : A, d ≠ 0 ∧ ∀ b : B, ∃ q : A[X], d • b = aeval θ q := by
  have hloc := isLocalization_of_finite (L := L) hinj
  have hfd : FiniteDimensional F L :=
    Module.Finite.of_isLocalization A B (nonZeroDivisors A) (Rₚ := F) (Sₚ := L)
  haveI : Algebra.IsSeparable F L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hinj
  have hinjL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have key : ∀ b : B, algebraMap B L b ∈ Set.range (algebraMap F L) →
      b ∈ Set.range (algebraMap A B) := by
    rintro b ⟨f, hf⟩
    have hbint : IsIntegral A b := Algebra.IsIntegral.isIntegral b
    have h1 : IsIntegral A (algebraMap B L b) := hbint.map (IsScalarTower.toAlgHom A B L)
    rw [← hf] at h1
    have h2 : IsIntegral A f :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A F L) (algebraMap F L).injective).1 h1
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (K := F)).1 h2
    refine ⟨a, hinjL ?_⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A F L, ha, hf]
  obtain ⟨e, he⟩ := Field.exists_primitive_element F L
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective (A := B) e
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hcint : IsIntegral A c := Algebra.IsIntegral.isIntegral c
  obtain ⟨r, hr, s, hs⟩ := hcint.isAlgebraic.exists_nonzero_dvd hc
  have hcL : algebraMap B L c ≠ 0 := (map_ne_zero_iff _ hinjL).2 hc0
  set θ : B := b * s with hθ
  have hθe : algebraMap B L θ = algebraMap A L r * e := by
    rw [hθ, map_mul, IsScalarTower.algebraMap_apply A B L, hs, map_mul, ← hbc]
    field_simp
  have hrF : algebraMap A F r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 hr
  have hθint : IsIntegral A θ := Algebra.IsIntegral.isIntegral θ
  have hθ'int : IsIntegral A (algebraMap B L θ) := hθint.map (IsScalarTower.toAlgHom A B L)
  have hθ'F : IsIntegral F (algebraMap B L θ) := hθ'int.tower_top
  have hmem : e ∈ F⟮algebraMap B L θ⟯ := by
    have : e = algebraMap F L (algebraMap A F r)⁻¹ * algebraMap B L θ := by
      have h1 : algebraMap F L (algebraMap A F r) = algebraMap A L r :=
        (IsScalarTower.algebraMap_apply A F L r).symm
      have hrL : algebraMap A L r ≠ 0 := h1 ▸ (map_ne_zero_iff _ (algebraMap F L).injective).2 hrF
      rw [hθe, map_inv₀, h1]
      field_simp
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)
  have htop : F⟮algebraMap B L θ⟯ = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← he]
    exact (IntermediateField.adjoin_simple_le_iff).2 hmem
  set θ' : L := algebraMap B L θ with hθ'
  -- power basis
  let pb0 : PowerBasis F F⟮θ'⟯ := IntermediateField.adjoin.powerBasis hθ'F
  let eqv : F⟮θ'⟯ ≃ₐ[F] L := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  let pb : PowerBasis F L := pb0.map eqv
  have hgen : pb.gen = θ' := by
    show eqv pb0.gen = θ'
    rfl
  -- not in the range
  obtain ⟨b0, hb0⟩ : ∃ b0 : B, b0 ∉ Set.range (algebraMap A B) := by
    by_contra h
    push Not at h
    exact hns fun x => h x
  have hθ'range : θ' ∉ Set.range (algebraMap F L) := by
    intro hr
    have hbot : F⟮θ'⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.2
      (IntermediateField.mem_bot.2 hr)
    have : algebraMap B L b0 ∈ Set.range (algebraMap F L) := by
      have hm : algebraMap B L b0 ∈ (⊤ : IntermediateField F L) := trivial
      rw [← htop, hbot] at hm
      exact IntermediateField.mem_bot.1 hm
    exact hb0 (key b0 this)
  refine ⟨θ, minpoly A θ, minpoly.monic hθint, minpoly.aeval A θ,
    fun p hp => minpoly.isIntegrallyClosed_dvd hθint hp, ?_, ?_, ?_⟩
  · have h1 : (minpoly A θ).map (algebraMap A F) = minpoly F θ' :=
      (minpoly.isIntegrallyClosed_eq_field_fractions F L hθint).symm
    have h2 := (minpoly.two_le_natDegree_iff hθ'F).2 hθ'range
    rwa [← h1, (minpoly.monic hθint).natDegree_map] at h2
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions F L hθint]
    exact minpoly.irreducible hθ'F
  · have hD : IsIntegral A (Algebra.discr F pb.basis) := by
      refine Algebra.discr_isIntegral (K := F) (L := L) (R := A) (b := pb.basis) fun i => ?_
      rw [pb.basis_eq_pow, hgen]
      exact hθ'int.pow i
    obtain ⟨d, hd⟩ := (IsIntegrallyClosed.isIntegral_iff (K := F)).1 hD
    have hD0 : Algebra.discr F pb.basis ≠ 0 := Algebra.discr_not_zero_of_basis F pb.basis
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [← hd, map_zero])
    refine ⟨d, hd0, fun b => ?_⟩
    have hz : IsIntegral A (algebraMap B L b) :=
      (Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom A B L)
    have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := A) (K := F) (B := pb)
      (by rw [hgen]; exact hθ'int) hz
    rw [hgen, ← hd, algebraMap_smul, Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q, hinjL ?_⟩
    rw [← aeval_algebraMap_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq
    rw [hq]
    exact map_smul (IsScalarTower.toAlgHom A B L) d b

end Generic

/-- **Primitive element in `B`.**  `B` is a finite domain over `A = K[t]` with `A ↪ B` not surjective.
There is `θ ∈ B` with monic minimal polynomial `g` over `A` (i.e. `g ∣ p` whenever `p(θ) = 0`), of degree
`≥ 2`, irreducible over `K(t)` (so `θ` generates `Frac B` over `K(t)`, a field extension of degree
`≥ 2`), and a nonzero conductor `d ∈ A` with `d • B ⊆ A[θ]`.

Proof sketch: `E = Frac B` is finite over `F = K(t)` (as `B` is finite over `A`), separable (char 0);
if `[E:F] = 1` then `B ⊆ F` is integral over the integrally closed `A`, so `B = A`, contradicting `hns`.
So `[E:F] ≥ 2`; take a primitive element of `E/F`, scale it into `B` (multiply by a nonzero element
of `A`), let `g = minpoly A θ` (`minpoly.isIntegrallyClosed_eq_field_fractions'`), and for the
conductor use `Algebra.discr_mul_isIntegral_mem_adjoin` (the discriminant of the power basis is
integral over `A`, hence in `A`, and nonzero by separability). -/
theorem stein_alg_primitive {K : Type*} [Field K] [CharZero K] {B : Type*} [CommRing B] [IsDomain B]
    [Algebra K[X] B] [Module.Finite K[X] B] (hinj : Function.Injective (algebraMap K[X] B))
    (hns : ¬ Function.Surjective (algebraMap K[X] B)) :
    ∃ (θ : B) (g : K[X][X]), g.Monic ∧ aeval θ g = 0 ∧ (∀ p : K[X][X], aeval θ p = 0 → g ∣ p) ∧
      2 ≤ g.natDegree ∧ Irreducible (g.map (algebraMap K[X] (RatFunc K))) ∧
      ∃ d : K[X], d ≠ 0 ∧ ∀ b : B, ∃ q : K[X][X], d • b = aeval θ q := by
  haveI : FaithfulSMul K[X] (FractionRing B) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq K[X] B (FractionRing B)]
    exact (IsFractionRing.injective B _).comp hinj)
  letI : Algebra (RatFunc K) (FractionRing B) := RatFunc.liftAlgebra K (FractionRing B)
  exact stein_generic (F := RatFunc K) (L := FractionRing B) hinj hns

end KLOS.Lsim

end
