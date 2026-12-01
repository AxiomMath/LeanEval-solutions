module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Fibres of a finite-type algebraic extension of a UFD are fields over a dense open set

Let `R` be a UFD of characteristic zero and `A` an `R`-algebra which is a domain, finitely generated
as an `R`-algebra, containing `R`, and algebraic over `R`.  Then there are an irreducible
`Φ ∈ R[X]` of positive degree and `g ≠ 0` in `R` such that `A/𝔪A` is a field for every maximal ideal
`𝔪 ∌ g` of `R` for which `Φ mod 𝔪` stays irreducible over `R/𝔪`.

Proof (not yet formalized).  `Frac A` is finite and separable (char 0) over `E = Frac R`; pick a
primitive element `x₀ ∈ A` (a primitive element of `E[A] = Frac A` can be scaled by an element of
`R` into `A`), and replace it by `x = c·x₀` with `c` the leading coefficient of its minimal
polynomial over `R` (`R` is a UFD, so the minimal polynomial can be taken primitive in `R[X]`),
so that `x` is integral over `R` with monic minimal polynomial `Φ ∈ R[X]`, irreducible in `R[X]`
by Gauss' lemma.  Then `D = R[x] ≅ R[X]/(Φ)` is free over `R` with basis `1, x, …, x^{d-1}`, and
`Frac D = Frac A`.  Since `A` is finitely generated over `R` there is `g ≠ 0` with `g·A ⊂ D`-style
denominators for the finitely many generators, i.e. `A_g = D_g`.  If `𝔪 ∌ g` is maximal with
`Φ mod 𝔪` irreducible, `A/𝔪A ≅ A_g/𝔪A_g ≅ D_g/𝔪D_g ≅ (R/𝔪)[X]/(Φ mod 𝔪)`, a field.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Link.SLE.Gen

section field
variable {R A L : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [Algebra R A]
  [Field L] [Algebra A L] [Algebra R L] [IsScalarTower R A L]

lemma algGF_exists_scale {E : Type*} [Field E] [Algebra R E] [IsFractionRing R E] [Algebra E L]
    [IsScalarTower R E L] (S : Set A) (z : L) (hz : z ∈ Algebra.adjoin E (algebraMap A L '' S)) :
    ∃ (r : R) (y : A), r ≠ 0 ∧ algebraMap A L y = r • z := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz => obtain ⟨a, ha, rfl⟩ := hz; exact ⟨1, a, one_ne_zero, by simp⟩
  | algebraMap e =>
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) e
    have hb0 : algebraMap R E b ≠ 0 := by
      simpa using nonZeroDivisors.ne_zero hb
    refine ⟨b, algebraMap R A a, nonZeroDivisors.ne_zero hb, ?_⟩
    have hc : algebraMap R E b * e = algebraMap R E a := by
      rw [← hab]; field_simp
    rw [← IsScalarTower.algebraMap_apply R A L, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R E L b, ← map_mul, hc, ← IsScalarTower.algebraMap_apply]
  | add x y _ _ hx hy =>
    obtain ⟨r1, y1, h1, e1⟩ := hx
    obtain ⟨r2, y2, h2, e2⟩ := hy
    refine ⟨r1 * r2, r2 • y1 + r1 • y2, mul_ne_zero h1 h2, ?_⟩
    have hsm : ∀ (r : R) (a : A), algebraMap A L (r • a) = r • algebraMap A L a :=
      fun r a => map_smul (IsScalarTower.toAlgHom R A L) r a
    simp only [map_add, hsm, e1, e2, smul_add, smul_smul]
    rw [mul_comm r2 r1]
  | mul x y _ _ hx hy =>
    obtain ⟨r1, y1, h1, e1⟩ := hx
    obtain ⟨r2, y2, h2, e2⟩ := hy
    refine ⟨r1 * r2, y1 * y2, mul_ne_zero h1 h2, ?_⟩
    rw [map_mul, e1, e2, smul_mul_smul_comm]

lemma algGF_exists_generator (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E] [Algebra E L]
    [IsScalarTower R E L] (hinj : Function.Injective (algebraMap A L)) [Algebra.FiniteType R A]
    [Algebra.IsAlgebraic R A] :
    ∃ x : A, IsIntegral R x ∧ ∀ y : A, ∃ b : R, b ≠ 0 ∧ ∃ q : R[X], b • y = aeval x q := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  haveI : CharZero E := charZero_of_injective_algebraMap (IsFractionRing.injective R E)
  set S : Set L := algebraMap A L '' (s : Set A) with hS
  have hSalg : ∀ z ∈ S, IsAlgebraic E z := by
    rintro _ ⟨a, -, rfl⟩
    have h1 : IsAlgebraic R (algebraMap A L a) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := R) a).algebraMap (A := L)
    obtain ⟨p, hp0, hp⟩ := h1
    exact ⟨p.map (algebraMap R E), (Polynomial.map_ne_zero_iff (IsFractionRing.injective R E)).2 hp0,
      by rwa [aeval_map_algebraMap]⟩
  haveI : Finite S := (s.finite_toSet.image _).to_subtype
  set F := IntermediateField.adjoin E S with hF
  haveI : FiniteDimensional E F :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => (hSalg z hz).isIntegral)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element E F
  have hFsub : F.toSubalgebra = Algebra.adjoin E S :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hSalg
  have hαmem : (α : L) ∈ Algebra.adjoin E S := by rw [← hFsub]; exact α.2
  obtain ⟨r0, y0, hr0, hy0⟩ := algGF_exists_scale (R := R) (E := E) (s : Set A) _ hαmem
  have hαint : IsIntegral E (α : L) := (Algebra.IsIntegral.isIntegral α).map F.val
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors R)
    (Rₘ := E) (α : L) hαint
  set c : R := (m : R) with hc
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero m.2
  have hsm : ∀ (r : R) (a : A), algebraMap A L (r • a) = r • algebraMap A L a :=
    fun r a => map_smul (IsScalarTower.toAlgHom R A L) r a
  refine ⟨c • y0, ?_, ?_⟩
  · rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom R A L) hinj]
    show IsIntegral R (algebraMap A L (c • y0))
    rw [hsm, hy0, smul_comm]
    exact hm.smul r0
  · intro y
    have hy : algebraMap A L y ∈ Algebra.adjoin E S := by
      have : y ∈ Algebra.adjoin R (s : Set A) := hs ▸ Algebra.mem_top
      induction this using Algebra.adjoin_induction with
      | mem z hz => exact Algebra.subset_adjoin ⟨z, hz, rfl⟩
      | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R E L]
        exact Subalgebra.algebraMap_mem _ _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    have hyF : algebraMap A L y ∈ F := by
      have : algebraMap A L y ∈ F.toSubalgebra := by rw [hFsub]; exact hy
      exact this
    set w : F := ⟨_, hyF⟩ with hwdef
    have hw : w ∈ IntermediateField.adjoin E {α} := by rw [hα]; trivial
    have hαalg : IsAlgebraic E α := Algebra.IsAlgebraic.isAlgebraic α
    have hw' : w ∈ Algebra.adjoin E {α} := by
      have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαalg
      rw [← this]; exact hw
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw'
    obtain ⟨p, hp⟩ := hw'
    have hp2 : aeval α p = w := hp
    have hp' : aeval (α : L) p = algebraMap A L y := by
      rw [show (α : L) = F.val α from rfl, aeval_algHom_apply, hp2]
      rfl
    set k : R := c * r0 with hk
    have hk0 : k ≠ 0 := mul_ne_zero hc0 hr0
    have hkE : algebraMap R E k ≠ 0 := by simpa using hk0
    set u : E := (algebraMap R E k)⁻¹ with hu
    have hxL : algebraMap A L (c • y0) = algebraMap E L (algebraMap R E k) * (α : L) := by
      rw [hsm, hy0, smul_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply R E L]
    have hαx : algebraMap E L u * algebraMap A L (c • y0) = α := by
      rw [hxL, ← mul_assoc, ← map_mul, hu, inv_mul_cancel₀ hkE, map_one, one_mul]
    set p' : E[X] := p.comp (C u * X) with hp'def
    have hp'' : aeval (algebraMap A L (c • y0)) p' = algebraMap A L y := by
      rw [hp'def, aeval_comp, ← hp']
      congr 1
      simp [hαx]
    obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p'
    refine ⟨b, nonZeroDivisors.ne_zero hbM, IsLocalization.integerNormalization (nonZeroDivisors R) p', ?_⟩
    apply hinj
    have h1 := aeval_map_algebraMap E (algebraMap A L (c • y0))
      (IsLocalization.integerNormalization (nonZeroDivisors R) p')
    rw [hb] at h1
    rw [hsm, ← hp'', ← aeval_algebraMap_apply, ← h1]
    exact (AlgHom.map_smul_of_tower _ b p').symm

end field
section key
variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]

lemma algGF_smul_aeval_eq (x : A) (r : R) (q : R[X]) : r • aeval x q = aeval x (C r * q) := by
  simp [Algebra.smul_def]

lemma algGF_exists_uniform [Algebra.FiniteType R A] (x : A)
    (hgen : ∀ y : A, ∃ b : R, b ≠ 0 ∧ ∃ q : R[X], b • y = aeval x q) :
    ∃ g : R, g ≠ 0 ∧ ∀ a : A, ∃ (N : ℕ) (q : R[X]), g ^ N • a = aeval x q := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  have key : ∀ t : Finset A, ∃ g : R, g ≠ 0 ∧ ∀ y ∈ t, ∃ q : R[X], g • y = aeval x q := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | insert y t hy ih =>
      obtain ⟨g, hg, hgt⟩ := ih
      obtain ⟨b, hb, q, hq⟩ := hgen y
      refine ⟨g * b, mul_ne_zero hg hb, ?_⟩
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨C g * q, by rw [mul_smul, hq, algGF_smul_aeval_eq]⟩
      · obtain ⟨q', hq'⟩ := hgt z hz
        exact ⟨C b * q', by rw [mul_comm, mul_smul, hq', algGF_smul_aeval_eq]⟩
  obtain ⟨g, hg, hgs⟩ := key s
  refine ⟨g, hg, fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin R (s : Set A) := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨q, hq⟩ := hgs z hz
    exact ⟨1, q, by simpa using hq⟩
  | algebraMap r => exact ⟨0, C r, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, q, hq⟩ := ha
    obtain ⟨M, q', hq'⟩ := hb
    refine ⟨N + M, C (g ^ M) * q + C (g ^ N) * q', ?_⟩
    have e1 : g ^ (N + M) • a = g ^ M • (g ^ N • a) := by rw [pow_add, mul_comm, mul_smul]
    have e2 : g ^ (N + M) • b = g ^ N • (g ^ M • b) := by rw [pow_add, mul_smul]
    rw [smul_add, e1, e2, hq, hq', algGF_smul_aeval_eq, algGF_smul_aeval_eq, map_add]
  | mul a b _ _ ha hb =>
    obtain ⟨N, q, hq⟩ := ha
    obtain ⟨M, q', hq'⟩ := hb
    refine ⟨N + M, q * q', ?_⟩
    have : g ^ (N + M) • (a * b) = (g ^ N • a) * (g ^ M • b) := by
      rw [smul_mul_smul_comm, pow_add]
    rw [this, hq, hq', map_mul]

lemma algGF_mem_map_ideal_aux (x : A) (g : R) (m : Ideal R)
    (hU : ∀ a : A, ∃ (N : ℕ) (q : R[X]), g ^ N • a = aeval x q) (a : A)
    (ha : a ∈ m.map (algebraMap R A)) :
    ∃ (N : ℕ) (q : R[X]), q ∈ m.map (C : R →+* R[X]) ∧ g ^ N • a = aeval x q := by
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, rfl⟩ := hz
    exact ⟨0, C r, Ideal.mem_map_of_mem _ hr, by simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, q, hqm, hq⟩ := ha
    obtain ⟨M, q', hqm', hq'⟩ := hb
    refine ⟨N + M, C (g ^ M) * q + C (g ^ N) * q', add_mem (Ideal.mul_mem_left _ _ hqm)
      (Ideal.mul_mem_left _ _ hqm'), ?_⟩
    have e1 : g ^ (N + M) • a = g ^ M • (g ^ N • a) := by rw [pow_add, mul_comm, mul_smul]
    have e2 : g ^ (N + M) • b = g ^ N • (g ^ M • b) := by rw [pow_add, mul_smul]
    rw [smul_add, e1, e2, hq, hq', algGF_smul_aeval_eq, algGF_smul_aeval_eq, map_add]
  | smul c a _ ha =>
    obtain ⟨N, q, hqm, hq⟩ := ha
    obtain ⟨M, q', hq'⟩ := hU c
    refine ⟨M + N, q' * q, Ideal.mul_mem_left _ _ hqm, ?_⟩
    have : g ^ (M + N) • (c • a) = (g ^ M • c) * (g ^ N • a) := by
      rw [smul_eq_mul, smul_mul_smul_comm, pow_add]
    rw [this, hq, hq', map_mul]

lemma algGF_fibre_field_aux [IsIntegrallyClosed R] [IsDomain A] [FaithfulSMul R A] (x : A)
    (hx : IsIntegral R x) (g : R)
    (hU : ∀ a : A, ∃ (N : ℕ) (q : R[X]), g ^ N • a = aeval x q)
    (m : Ideal R) (hm : m.IsMaximal) (hg : g ∉ m)
    (hirr : Irreducible ((minpoly R x).map (Ideal.Quotient.mk m))) :
    IsField (A ⧸ m.map (algebraMap R A)) := by
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Fact (Irreducible ((minpoly R x).map (Ideal.Quotient.mk m))) := ⟨hirr⟩
  set I := m.map (algebraMap R A) with hI
  set Φ := minpoly R x with hΦ
  -- nontriviality
  have hne : (1 : A ⧸ I) ≠ 0 := by
    intro h1
    have h1' : (1 : A) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h1
    obtain ⟨N, q, hqm, hq⟩ := algGF_mem_map_ideal_aux x g m hU 1 h1'
    have hdvd : Φ ∣ C (g ^ N) - q := by
      apply minpoly.isIntegrallyClosed_dvd hx
      rw [map_sub, ← hq]
      simp [Algebra.smul_def]
    have hq0 : q.map (Ideal.Quotient.mk m) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact (Ideal.mem_map_C_iff.1 hqm) n
    have hd := Polynomial.map_dvd (Ideal.Quotient.mk m) hdvd
    rw [Polynomial.map_sub, Polynomial.map_C, hq0, sub_zero, map_pow] at hd
    have hgm : Ideal.Quotient.mk m g ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    have hu : IsUnit (Ideal.Quotient.mk m g ^ N) := (pow_ne_zero N hgm).isUnit
    exact hirr.not_isUnit (isUnit_of_dvd_unit hd (Polynomial.isUnit_C.2 hu))
  have hgm : Ideal.Quotient.mk m g ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  let mk' : R ⧸ m →+* A ⧸ I := Ideal.quotientMap I (algebraMap R A) Ideal.le_comap_map
  have hcomp : mk'.comp (Ideal.Quotient.mk m) = (Ideal.Quotient.mk I).comp (algebraMap R A) :=
    Ideal.quotientMap_comp_mk _
  have hev : ∀ r : R[X], eval₂ mk' (Ideal.Quotient.mk I x) (r.map (Ideal.Quotient.mk m)) =
      Ideal.Quotient.mk I (aeval x r) := by
    intro r
    rw [eval₂_map, hcomp, ← hom_eval₂, aeval_def]
  have hroot : eval₂ mk' (Ideal.Quotient.mk I x) (Φ.map (Ideal.Quotient.mk m)) = 0 := by
    rw [hev, hΦ, minpoly.aeval, map_zero]
  let ι : AdjoinRoot (Φ.map (Ideal.Quotient.mk m)) →+* A ⧸ I := AdjoinRoot.lift mk' _ hroot
  have hι : ∀ r : R[X], ι (AdjoinRoot.mk _ (r.map (Ideal.Quotient.mk m))) =
      Ideal.Quotient.mk I (aeval x r) := by
    intro r
    rw [← hev]
    simp [ι]
  have hsurj : Function.Surjective ι := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨N, q, hq⟩ := hU a
    obtain ⟨h, hh⟩ : ∃ h : R, Ideal.Quotient.mk m h * Ideal.Quotient.mk m g = 1 := by
      obtain ⟨h', hh'⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk m g)⁻¹
      exact ⟨h', by rw [hh']; exact inv_mul_cancel₀ hgm⟩
    refine ⟨AdjoinRoot.mk _ ((C (h ^ N) * q).map (Ideal.Quotient.mk m)), ?_⟩
    rw [hι, ← algGF_smul_aeval_eq, ← hq, Ideal.Quotient.eq]
    have h1 : h ^ N * g ^ N - 1 ∈ m := by
      rw [← Ideal.Quotient.eq, map_mul, map_pow, map_pow, ← mul_pow, hh, one_pow, map_one]
    have h2 : algebraMap R A (h ^ N * g ^ N - 1) ∈ I := Ideal.mem_map_of_mem _ h1
    have h3 : h ^ N • g ^ N • a - a = algebraMap R A (h ^ N * g ^ N - 1) * a := by
      simp [Algebra.smul_def, sub_mul, mul_assoc]
    rw [h3]
    exact Ideal.mul_mem_right _ _ h2
  haveI : Nontrivial (A ⧸ I) := ⟨⟨1, 0, hne⟩⟩
  exact MulEquiv.isField (Field.toIsField _)
    (RingEquiv.ofBijective ι ⟨ι.injective, hsurj⟩).symm.toMulEquiv

end key

theorem exists_irreducible_poly_fibre_field (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CharZero R] (A : Type*) [CommRing A] [IsDomain A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.FiniteType R A] [Algebra.IsAlgebraic R A] :
    ∃ (Φ : R[X]) (g : R), Irreducible Φ ∧ 0 < Φ.natDegree ∧ g ≠ 0 ∧
      ∀ m : Ideal R, m.IsMaximal → g ∉ m → Irreducible (Φ.map (Ideal.Quotient.mk m)) →
        IsField (A ⧸ m.map (algebraMap R A)) := by
  classical
  have hfa : Function.Injective (algebraMap R (FractionRing A)) := by
    rw [IsScalarTower.algebraMap_eq R A (FractionRing A)]
    exact (IsFractionRing.injective A (FractionRing A)).comp (FaithfulSMul.algebraMap_injective R A)
  haveI : FaithfulSMul R (FractionRing A) := (faithfulSMul_iff_algebraMap_injective R _).2 hfa
  letI : Algebra (FractionRing R) (FractionRing A) := FractionRing.liftAlgebra R (FractionRing A)
  haveI : IsScalarTower R (FractionRing R) (FractionRing A) :=
    FractionRing.isScalarTower_liftAlgebra R (FractionRing A)
  obtain ⟨x, hx, hgen⟩ := algGF_exists_generator (R := R) (A := A) (L := FractionRing A) (FractionRing R)
    (IsFractionRing.injective A (FractionRing A))
  obtain ⟨g, hg, hU⟩ := algGF_exists_uniform x hgen
  have hirr : Irreducible (minpoly R x) := by
    rw [(minpoly.monic hx).irreducible_iff_irreducible_map_fraction_map (K := FractionRing R)]
    have hxL : IsIntegral R (algebraMap A (FractionRing A) x) := hx.map (IsScalarTower.toAlgHom R A _)
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (S := FractionRing A) (FractionRing R) hxL
    rw [minpoly.algebraMap_eq (A := R) (IsFractionRing.injective A (FractionRing A))] at h1
    rw [← h1]
    exact minpoly.irreducible (hxL.tower_top)
  refine ⟨minpoly R x, g, hirr, minpoly.natDegree_pos hx, hg, ?_⟩
  intro m hm hgm hirr'
  exact algGF_fibre_field_aux x hx g hU m hm hgm hirr'

end KLOS.Link.SLE.Gen

end
