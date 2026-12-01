module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

set_option maxSynthPendingDepth 3

/-!
# L1 (JD-a), algebraic core: a finite étale cover trivialising a finite separable extension

Let `A` be an integrally closed domain with fraction field `K` of characteristic `0` and `L/K` a
finite extension.  For every finite subset `s ⊂ L` there is `a ≠ 0` in `A` and a finite étale
faithfully flat `A_a`-algebra `B = A_a[t]/(minpoly θ)` together with an injective ring map
`ψ : B → L` (`t ↦ θ`, `θ` a primitive element integral over `A`) whose range contains `A[s]`
(`exists_cover`).
-/

@[expose] public noncomputable section

open Polynomial

universe u
namespace KLOS.Neron.Spec.R2L1

variable (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K]
  (L : Type u) [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]

theorem exists_generator : ∃ θ : L, IsIntegral A θ ∧ IntermediateField.adjoin K {θ} = ⊤ := by
  obtain ⟨θ₀, h⟩ := Field.exists_primitive_element K L
  have hint : IsIntegral K θ₀ := Algebra.IsIntegral.isIntegral θ₀
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors A) θ₀ hint
  refine ⟨m • θ₀, hm, ?_⟩
  have hm0 : algebraMap A K (m : A) ≠ 0 := by
    intro h0
    have : (m : A) = 0 := (IsFractionRing.injective A K) (by simpa using h0)
    exact nonZeroDivisors.coe_ne_zero m this
  refine top_unique ?_
  rw [← h, IntermediateField.adjoin_simple_le_iff]
  have hs : m • θ₀ = algebraMap A L (m : A) * θ₀ := by
    rw [Submonoid.smul_def, Algebra.smul_def]
  have e : θ₀ = algebraMap K L (algebraMap A K (m : A))⁻¹ * (m • θ₀) := by
    rw [hs, ← mul_assoc, IsScalarTower.algebraMap_apply A K L, ← map_mul,
      inv_mul_cancel₀ hm0, map_one, one_mul]
  have := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin K {m • θ₀}) (algebraMap A K (m : A))⁻¹)
    (IntermediateField.mem_adjoin_simple_self K (m • θ₀))
  rwa [← e] at this

theorem minpoly_map_eq {θ : L} (hθ : IsIntegral A θ) :
    (minpoly A θ).map (algebraMap A K) = minpoly K θ :=
  (minpoly.isIntegrallyClosed_eq_field_fractions' K hθ).symm

include K in
theorem exists_sep_data (θ : L) (hθ : IsIntegral A θ) :
    ∃ d : A, d ≠ 0 ∧ ∃ U V : A[X], derivative (minpoly A θ) * U + minpoly A θ * V = C d := by
  have hsep : (minpoly K θ).Separable := Algebra.IsSeparable.isSeparable K θ
  obtain ⟨u, v, huv⟩ := hsep
  obtain ⟨bu, hbu0, hbu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) (S := K) u
  obtain ⟨bv, hbv0, hbv⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) (S := K) v
  refine ⟨bu * bv, mul_ne_zero (nonZeroDivisors.ne_zero hbu0) (nonZeroDivisors.ne_zero hbv0),
    bu • IsLocalization.integerNormalization (nonZeroDivisors A) v,
    bv • IsLocalization.integerNormalization (nonZeroDivisors A) u, ?_⟩
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  have hm := minpoly_map_eq A K L hθ
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_smul,
    Polynomial.map_smul, hbu, hbv, ← Polynomial.derivative_map, hm, Polynomial.map_C]
  have e1 : ∀ (b : A) (p : K[X]), b • p = C (algebraMap A K b) * p := fun b p => by
    rw [Algebra.smul_def]; rfl
  simp only [e1, Polynomial.smul_eq_C_mul, map_mul]
  linear_combination (C (algebraMap A K bu) * C (algebraMap A K bv)) * huv

section Cover

variable {A L}

theorem isUnit_algebraMap_L (hinj : Function.Injective (algebraMap A L)) {a : A} (ha : a ≠ 0) :
    IsUnit (algebraMap A L a) :=
  isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hinj).2 ha)

/-- `Aₐ → L`. -/
def locL (hinj : Function.Injective (algebraMap A L)) (a : A) (ha : a ≠ 0) :
    Localization.Away a →+* L :=
  IsLocalization.Away.lift a (g := algebraMap A L) (isUnit_algebraMap_L hinj ha)

/-- `Aₐ → K`. -/
def locK (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] (a : A) (ha : a ≠ 0) :
    Localization.Away a →+* K :=
  IsLocalization.Away.lift a (g := algebraMap A K) (by
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 ha))

theorem locL_comp (hinj : Function.Injective (algebraMap A L)) (a : A) (ha : a ≠ 0) :
    (locL hinj a ha).comp (algebraMap A (Localization.Away a)) = algebraMap A L :=
  IsLocalization.Away.lift_comp (S := Localization.Away a) a _

theorem locK_comp (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] (a : A) (ha : a ≠ 0) :
    (locK K a ha).comp (algebraMap A (Localization.Away a)) = algebraMap A K :=
  IsLocalization.Away.lift_comp (S := Localization.Away a) a _

theorem locL_eq (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [IsScalarTower A K L] (hinj : Function.Injective (algebraMap A L)) (a : A) (ha : a ≠ 0) :
    (algebraMap K L).comp (locK K a ha) = locL hinj a ha := by
  apply IsLocalization.ringHom_ext (Submonoid.powers a)
  rw [RingHom.comp_assoc, locK_comp, locL_comp, ← IsScalarTower.algebraMap_eq]

theorem etale_adjoinRoot (R : Type u) [CommRing R] (f : R[X]) (hf : f.Monic)
    (h : ∃ p1 p2 : R[X], derivative f * p1 + f * p2 = 1) : Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨p1, p2, h⟩ := h
  let P : StandardEtalePair R := ⟨f, hf, 1, ⟨p1, p2, 0, by simpa using h⟩⟩
  have : Algebra.Etale R P.Ring := inferInstance
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by simp [P]
  haveI : IsLocalization.Away (AdjoinRoot.mk P.f P.g) (AdjoinRoot f) :=
    IsLocalization.away_of_isUnit_of_bijective _ hu Function.bijective_id
  let e := IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk P.f P.g))
    (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot f)
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.restrictScalars R))

/-- The cover ring `Aₐ[t]/(minpoly)`. -/
abbrev coverRing (θ : L) (a : A) : Type u :=
  AdjoinRoot ((minpoly A θ).map (algebraMap A (Localization.Away a)))

theorem etale_coverRing {θ : L} (hθ : IsIntegral A θ) {d : A} {U V : A[X]}
    (hUV : derivative (minpoly A θ) * U + minpoly A θ * V = C d) {a : A}
    (hd : IsUnit (algebraMap A (Localization.Away a) d)) :
    Algebra.Etale (Localization.Away a) (coverRing θ a) := by
  apply etale_adjoinRoot _ _ ((minpoly.monic hθ).map _)
  obtain ⟨w, hw⟩ := hd.exists_right_inv
  refine ⟨C w * U.map (algebraMap A (Localization.Away a)),
    C w * V.map (algebraMap A (Localization.Away a)), ?_⟩
  have := congrArg (Polynomial.map (algebraMap A (Localization.Away a))) hUV
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.derivative_map] at this ⊢
  have hc : C w * C (algebraMap A (Localization.Away a) d) = 1 := by
    rw [← C_mul, mul_comm, hw, map_one]
  linear_combination (C w) * this + hc

theorem coverMap_aux {θ : L} (hθ : IsIntegral A θ) (hinj : Function.Injective (algebraMap A L))
    {a : A} (ha : a ≠ 0) :
    Polynomial.eval₂ (locL hinj a ha) θ ((minpoly A θ).map (algebraMap A (Localization.Away a))) = 0 := by
  rw [Polynomial.eval₂_map, locL_comp, ← Polynomial.aeval_def, minpoly.aeval]

/-- `Aₐ[t]/(minpoly) → L`, `t ↦ θ`. -/
def coverMap {θ : L} (hθ : IsIntegral A θ) (hinj : Function.Injective (algebraMap A L))
    {a : A} (ha : a ≠ 0) : coverRing θ a →+* L :=
  AdjoinRoot.lift (locL hinj a ha) θ (coverMap_aux hθ hinj ha)

theorem coverMap_of {θ : L} (hθ : IsIntegral A θ) (hinj : Function.Injective (algebraMap A L))
    {a : A} (ha : a ≠ 0) (x : Localization.Away a) :
    coverMap hθ hinj ha (algebraMap (Localization.Away a) (coverRing θ a) x) = locL hinj a ha x := by
  simp [coverMap, AdjoinRoot.algebraMap_eq]

theorem coverMap_root {θ : L} (hθ : IsIntegral A θ) (hinj : Function.Injective (algebraMap A L))
    {a : A} (ha : a ≠ 0) :
    coverMap hθ hinj ha (AdjoinRoot.root _) = θ := by
  simp [coverMap]

theorem locK_injective (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] (a : A) (ha : a ≠ 0) :
    Function.Injective (locK K a ha) := by
  refine (IsLocalization.lift_injective_iff (M := Submonoid.powers a) (S := Localization.Away a) _).2 ?_
  intro x y
  constructor
  · intro h
    have h2 := congrArg (locK K a ha) h
    rwa [← RingHom.comp_apply, ← RingHom.comp_apply, locK_comp] at h2
  · intro h
    have := IsFractionRing.injective A K h
    rw [this]

theorem coverMap_injective (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K] [Algebra K L]
    [IsScalarTower A K L] [FiniteDimensional K L] {θ : L} (hθ : IsIntegral A θ)
    (hinj : Function.Injective (algebraMap A L)) {a : A} (ha : a ≠ 0) :
    Function.Injective (coverMap hθ hinj ha) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  simp only [coverMap, AdjoinRoot.lift_mk] at hx
  rw [AdjoinRoot.mk_eq_zero]
  haveI := Localization.Away.isDomain ha
  set ma := (minpoly A θ).map (algebraMap A (Localization.Away a)) with hma
  have hmon : ma.Monic := (minpoly.monic hθ).map _
  have hr : Polynomial.eval₂ (locL hinj a ha) θ (p %ₘ ma) = 0 := by
    have := Polynomial.modByMonic_add_div p ma
    have h2 := congrArg (Polynomial.eval₂ (locL hinj a ha) θ) this
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hx] at h2
    rw [hma, coverMap_aux hθ hinj ha, zero_mul, add_zero] at h2
    exact h2
  by_contra hdvd
  have hr0 : p %ₘ ma ≠ 0 := fun h0 => hdvd ((Polynomial.modByMonic_eq_zero_iff_dvd hmon).1 h0)
  have hmapma : ma.map (locK K a ha) = minpoly K θ := by
    rw [hma, Polynomial.map_map, locK_comp, minpoly_map_eq A K L hθ]
  have hdeg := Polynomial.degree_modByMonic_lt p hmon
  have hle := minpoly.degree_le_of_ne_zero K θ
    (p := (p %ₘ ma).map (locK K a ha)) (by
      intro h0
      exact hr0 (Polynomial.map_injective _ (locK_injective K a ha) (by simpa using h0))) (by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, locL_eq K hinj a ha]; exact hr)
  have h1 := lt_of_le_of_lt (Polynomial.degree_map_le (f := locK K a ha)) hdeg
  have h2 := lt_of_le_of_lt hle h1
  rw [← hmapma, hmon.degree_map] at h2
  exact lt_irrefl _ h2

theorem exists_denominator (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [IsScalarTower A K L] {θ : L} (hθ : IsIntegral A θ) (hgen : IntermediateField.adjoin K {θ} = ⊤)
    (hinj : Function.Injective (algebraMap A L)) (y : L) :
    ∃ e : A, e ≠ 0 ∧ ∀ (a : A) (ha : a ≠ 0), e ∣ a → y ∈ (coverMap hθ hinj ha).range := by
  have hal : IsAlgebraic K θ := (IsFractionRing.isAlgebraic_iff A K L).1 hθ.isAlgebraic
  have hy : y ∈ IntermediateField.adjoin K {θ} := by rw [hgen]; trivial
  have hy' : y ∈ (IntermediateField.adjoin K {θ}).toSubalgebra := hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hal,
    Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨q, rfl⟩ := hy'
  obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) (S := K) q
  refine ⟨b, nonZeroDivisors.ne_zero hb0, ?_⟩
  intro a ha hba
  obtain ⟨c, rfl⟩ := hba
  have hb' : IsUnit (algebraMap A (Localization.Away (b * c)) b) :=
    isUnit_of_mul_isUnit_left (by
      have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (b * c)) (b * c)
      rwa [map_mul] at this)
  obtain ⟨w, hw⟩ := hb'.exists_right_inv
  refine ⟨AdjoinRoot.mk _ (C w * (IsLocalization.integerNormalization (nonZeroDivisors A) q).map
    (algebraMap A (Localization.Away (b * c)))), ?_⟩
  simp only [coverMap, AdjoinRoot.lift_mk, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  rw [Polynomial.eval₂_map, locL_comp]
  have h1 : Polynomial.aeval θ (IsLocalization.integerNormalization (nonZeroDivisors A) q) =
      algebraMap A L b * Polynomial.aeval θ q := by
    have := congrArg (Polynomial.aeval θ) hb
    rw [Polynomial.aeval_map_algebraMap] at this
    rw [this, AlgHom.map_smul_of_tower, Algebra.smul_def]
  rw [← Polynomial.aeval_def, h1, ← mul_assoc]
  have h2 : locL hinj (b * c) ha w * algebraMap A L b = 1 := by
    rw [← locL_comp hinj (b * c) ha, RingHom.comp_apply, ← map_mul, show w * algebraMap A (Localization.Away (b * c)) b = 1 by rw [mul_comm w]; exact hw, map_one]
  rw [h2, one_mul]; rfl

theorem exists_cover (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K]
    [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L] (s : Finset L) :
    ∃ a : A, a ≠ 0 ∧ ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (Localization.Away a) B)
      (ψ : B →+* L), Module.Finite (Localization.Away a) B ∧ Algebra.Etale (Localization.Away a) B ∧
      Module.FaithfullyFlat (Localization.Away a) B ∧ Function.Injective ψ ∧
      (∀ x : A, ψ (algebraMap (Localization.Away a) B (algebraMap A (Localization.Away a) x)) =
        algebraMap A L x) ∧ ∀ y ∈ Algebra.adjoin A (s : Set L), y ∈ ψ.range := by
  have hinj : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  obtain ⟨θ, hθ, hgen⟩ := exists_generator A K L
  obtain ⟨d, hd0, U, V, hUV⟩ := exists_sep_data A K L θ hθ
  have hden := fun y => exists_denominator K hθ hgen hinj y
  choose e he0 he using hden
  set a : A := d * ∏ y ∈ s, e y with ha_def
  have ha : a ≠ 0 := mul_ne_zero hd0 (Finset.prod_ne_zero_iff.2 fun y _ => he0 y)
  haveI := Localization.Away.isDomain ha
  have hmon : ((minpoly A θ).map (algebraMap A (Localization.Away a))).Monic :=
    (minpoly.monic hθ).map _
  haveI : Module.Finite (Localization.Away a) (coverRing θ a) := hmon.finite_adjoinRoot
  haveI : Module.Free (Localization.Away a) (coverRing θ a) := hmon.free_adjoinRoot
  haveI : Nontrivial (coverRing θ a) := by
    apply AdjoinRoot.nontrivial
    rw [(minpoly.monic hθ).degree_map]
    exact (minpoly.degree_pos hθ).ne'
  have hda : IsUnit (algebraMap A (Localization.Away a) d) :=
    isUnit_of_mul_isUnit_left (by
      have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
      rwa [ha_def, map_mul] at this)
  refine ⟨a, ha, coverRing θ a, inferInstance, inferInstance, coverMap hθ hinj ha, inferInstance,
    etale_coverRing hθ hUV hda, inferInstance, coverMap_injective K hθ hinj ha, ?_, ?_⟩
  · intro x
    rw [coverMap_of, ← RingHom.comp_apply, locL_comp]
  · intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      refine he x a ha ?_
      exact (Finset.dvd_prod_of_mem e (Finset.mem_coe.1 hx)).trans (Dvd.intro_left d rfl)
    | algebraMap r =>
      refine ⟨algebraMap (Localization.Away a) (coverRing θ a) (algebraMap A _ r), ?_⟩
      rw [coverMap_of, ← RingHom.comp_apply, locL_comp]
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

end Cover

end KLOS.Neron.Spec.R2L1

end
