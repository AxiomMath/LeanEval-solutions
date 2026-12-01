module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Multiplicatively independent shifts in a number field

For distinct `a b` in a number field `F` and any `m`, there are rationals `c₁, …, c_m` such that
the ratios `(a - cᵢ)/(b - cᵢ)` are multiplicatively independent. The `cᵢ` are chosen inductively
together with nonzero primes `Qᵢ` of `𝓞 F` such that `a - cⱼ` lies in `Qⱼ` while `b - cⱼ` and all
`a - cᵢ`, `b - cᵢ` (`i < j`) do not; the `Qⱼ`-adic valuation then separates the exponents. The
primes come from a Schur-type lemma (a nonconstant integer polynomial has prime divisors of its
values outside any finite set) and lying over in `ℤ[A] ⊆ 𝓞 F`.
-/

@[expose] public noncomputable section

namespace KLOS.Link.NF

open Polynomial IsDedekindDomain NumberField

/-- Schur's lemma: values of a nonconstant integer polynomial have prime factors avoiding any
given nonzero integer, at arguments avoiding any finite set. -/
private theorem schur (h : ℤ[X]) (hdeg : 0 < h.degree) (n : ℤ) (hn : n ≠ 0) (E : Finset ℤ) :
    ∃ c : ℤ, c ∉ E ∧ h.eval c ≠ 0 ∧
      ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ (ℓ : ℤ) ∣ n ∧ (ℓ : ℤ) ∣ h.eval c := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at hdeg
  have hCa : ∀ v, h ≠ C v := fun v H => absurd hdeg (by rw [H]; exact not_lt.mpr degree_C_le)
  obtain ⟨c0, hc0⟩ := Infinite.exists_notMem_finset h.roots.toFinset
  have ha0 : h.eval c0 ≠ 0 := by
    intro H; apply hc0; simp [Multiset.mem_toFinset, mem_roots hh0, IsRoot, H]
  set a0 := h.eval c0
  set T : Finset ℤ :=
    E ∪ (h.roots.toFinset ∪ (h - C a0).roots.toFinset ∪ (h - C (-a0)).roots.toFinset)
  have hinj : Function.Injective (fun t : ℤ => c0 + t * (a0 * n)) := by
    intro s t hst
    exact mul_right_cancel₀ (mul_ne_zero ha0 hn) (add_left_cancel hst)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (T.preimage _ hinj.injOn)
  rw [Finset.mem_preimage] at ht
  set c := c0 + t * (a0 * n) with hcdef
  simp only [T, Finset.mem_union, not_or, Multiset.mem_toFinset, mem_roots_sub_C',
    mem_roots hh0, IsRoot.def] at ht
  obtain ⟨hcE, ⟨hc1, hc2⟩, hc3⟩ := ht
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub c c0 h
  have hc : c - c0 = t * (a0 * n) := by rw [hcdef]; ring
  set u := 1 + t * n * k
  have hv : h.eval c = a0 * u := by rw [hc] at hk; linear_combination hk
  have hu1 : u.natAbs ≠ 1 := by
    intro H
    rcases Int.natAbs_eq_iff.mp H with H | H
    · exact hc2 ⟨hCa _, by rw [hv, H]; simp⟩
    · exact hc3 ⟨hCa _, by rw [hv, H]; simp⟩
  obtain ⟨p, hp, hpu⟩ := Int.exists_prime_and_dvd hu1
  refine ⟨c, hcE, hc1, p.natAbs, Int.prime_iff_natAbs_prime.mp hp, ?_, ?_⟩
  · rw [Int.natAbs_dvd]
    intro hpn
    apply hp.not_unit
    have : p ∣ u - t * n * k := dvd_sub hpu (by
      rw [mul_assoc, mul_comm t, mul_assoc]; exact dvd_mul_of_dvd_left hpn _)
    simp only [u, add_sub_cancel_right] at this
    exact isUnit_of_dvd_one this
  · rw [Int.natAbs_dvd, hv]
    exact dvd_mul_of_dvd_right hpu a0

/-- An element killed by an integer polynomial is not an integer at which it does not vanish. -/
private theorem ne_intCast_of_aeval {O : Type*} [CommRing O] [CharZero O] (x : O) (g : ℤ[X])
    (hg : aeval x g = 0) (c : ℤ) (hc : g.eval c ≠ 0) : x ≠ (c : O) := by
  rintro rfl
  apply hc
  rw [← eq_intCast (algebraMap ℤ O) c, aeval_algebraMap_apply] at hg
  simpa using hg

/-- Lying over in `ℤ[A] ⊆ O`: if `ℓ` divides the minimal polynomial of `A` at `c`, some prime of
`O` contains both `A - c` and `ℓ`. -/
private theorem exists_prime_over {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    [Algebra.IsIntegral ℤ O] (A : O) (c : ℤ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hdvd : (ℓ : ℤ) ∣ (minpoly ℤ A).eval c) :
    ∃ Q : Ideal O, Q.IsPrime ∧ A - (c : O) ∈ Q ∧ (ℓ : O) ∈ Q := by
  have hA : IsIntegral ℤ A := Algebra.IsIntegral.isIntegral A
  let pb := Algebra.adjoin.powerBasis' hA
  have hmin : minpoly ℤ pb.gen = minpoly ℤ A := by
    rw [Algebra.adjoin.powerBasis'_gen]
    exact (minpoly.algebraMap_eq (B := Algebra.adjoin ℤ {A}) (B' := O) Subtype.val_injective
      ⟨A, Algebra.subset_adjoin rfl⟩).symm
  have hy : aeval ((c : ZMod ℓ)) (minpoly ℤ pb.gen) = 0 := by
    rw [hmin, ← eq_intCast (algebraMap ℤ (ZMod ℓ)) c, aeval_algebraMap_apply]
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hdvd
  let φ := pb.lift (c : ZMod ℓ) hy
  haveI : Algebra.IsIntegral (Algebra.adjoin ℤ {A}) O := Algebra.IsIntegral.tower_top ℤ
  haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) ⊥ (by
    intro x hx
    simp only [Ideal.mem_comap, Ideal.mem_bot] at hx
    have : x = 0 := Subtype.ext hx
    simp [this])
  refine ⟨Q, hQ, ?_, ?_⟩
  · have hmem : pb.gen - (c : Algebra.adjoin ℤ {A}) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, PowerBasis.lift_gen, map_intCast, sub_self]
    rw [← hQP, Ideal.mem_comap] at hmem
    simpa [pb, Algebra.adjoin.powerBasis'_gen] using hmem
  · have hmem : (ℓ : Algebra.adjoin ℤ {A}) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    rw [← hQP, Ideal.mem_comap] at hmem
    simpa using hmem

/-- One step of the construction: a nonzero prime `Q` of `𝓞 F` and an integer `c` with
`A - c ∈ Q`, `A ≠ c`, `B ≠ c`, and a given nonzero integer outside `Q`. -/
private theorem exists_step_int {F : Type*} [Field F] [NumberField F] (A B : 𝓞 F) (n : ℤ)
    (hn : n ≠ 0) :
    ∃ c : ℤ, ∃ Q : HeightOneSpectrum (𝓞 F), A - (c : 𝓞 F) ∈ Q.asIdeal ∧
      A - (c : 𝓞 F) ≠ 0 ∧ B - (c : 𝓞 F) ≠ 0 ∧ (n : 𝓞 F) ∉ Q.asIdeal := by
  have hA : IsIntegral ℤ A := Algebra.IsIntegral.isIntegral A
  have hB : IsIntegral ℤ B := Algebra.IsIntegral.isIntegral B
  obtain ⟨c, hcE, hev, ℓ, hℓ, hℓn, hℓd⟩ :=
    schur (minpoly ℤ A) (minpoly.degree_pos hA) n hn (minpoly ℤ B).roots.toFinset
  haveI := Fact.mk hℓ
  obtain ⟨Q, hQ, hAQ, hℓQ⟩ := exists_prime_over A c ℓ hℓd
  have hQ0 : Q ≠ ⊥ := by
    intro H
    rw [H, Ideal.mem_bot] at hℓQ
    exact hℓ.ne_zero (by exact_mod_cast hℓQ)
  refine ⟨c, ⟨Q, hQ, hQ0⟩, hAQ, ?_, ?_, ?_⟩
  · exact sub_ne_zero.mpr (ne_intCast_of_aeval A _ (minpoly.aeval ℤ A) c hev)
  · refine sub_ne_zero.mpr (ne_intCast_of_aeval B _ (minpoly.aeval ℤ B) c ?_)
    intro H
    apply hcE
    simp [Multiset.mem_toFinset, mem_roots (minpoly.ne_zero hB), IsRoot.def, H]
  · intro hnQ
    have hcop : IsCoprime (ℓ : ℤ) n :=
      (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hℓ).irreducible).mpr hℓn
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : ((u * ℓ + v * n : ℤ) : 𝓞 F) ∈ Q := by
      push_cast
      exact Q.add_mem (Q.mul_mem_left _ hℓQ) (Q.mul_mem_left _ hnQ)
    rw [huv, Int.cast_one] at h1
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- The step, avoiding a given nonzero element of `𝓞 F`. -/
private theorem exists_step {F : Type*} [Field F] [NumberField F] (A B y : 𝓞 F) (hy : y ≠ 0) :
    ∃ c : ℤ, ∃ Q : HeightOneSpectrum (𝓞 F), A - (c : 𝓞 F) ∈ Q.asIdeal ∧
      A - (c : 𝓞 F) ≠ 0 ∧ B - (c : 𝓞 F) ≠ 0 ∧ y ∉ Q.asIdeal := by
  have hN : ((Ideal.absNorm (Ideal.span {y}) : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hy
  obtain ⟨c, Q, h1, h2, h3, h4⟩ := exists_step_int A B _ hN
  refine ⟨c, Q, h1, h2, h3, fun hyQ => h4 ?_⟩
  have := (Ideal.span_singleton_le_iff_mem _).mpr hyQ (Ideal.absNorm_mem (Ideal.span {y}))
  simpa using this

/-- The inductive construction of the shifts and primes. -/
private theorem exists_seq {F : Type*} [Field F] [NumberField F] (A B D : 𝓞 F) (hAB : A - B ≠ 0)
    (hD : D ≠ 0) (m : ℕ) :
    ∃ cs : ℕ → ℤ, ∃ Qs : ℕ → HeightOneSpectrum (𝓞 F), ∀ j < m,
      A - (cs j : 𝓞 F) ∈ (Qs j).asIdeal ∧ A - (cs j : 𝓞 F) ≠ 0 ∧ B - (cs j : 𝓞 F) ≠ 0 ∧
      D ∉ (Qs j).asIdeal ∧ A - B ∉ (Qs j).asIdeal ∧
      ∀ i < j, A - (cs i : 𝓞 F) ∉ (Qs j).asIdeal ∧ B - (cs i : 𝓞 F) ∉ (Qs j).asIdeal := by
  induction m with
  | zero =>
    obtain ⟨_, Q0, -⟩ := exists_step A B 1 one_ne_zero
    exact ⟨0, fun _ => Q0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨cs, Qs, H⟩ := ih
    set y := D * (A - B) * ∏ i ∈ Finset.range m, ((A - (cs i : 𝓞 F)) * (B - (cs i : 𝓞 F)))
    have hy : y ≠ 0 := mul_ne_zero (mul_ne_zero hD hAB) (Finset.prod_ne_zero_iff.mpr
      fun i hi => mul_ne_zero (H i (Finset.mem_range.mp hi)).2.1
        (H i (Finset.mem_range.mp hi)).2.2.1)
    obtain ⟨c, Q, h1, h2, h3, h4⟩ := exists_step A B y hy
    refine ⟨Function.update cs m c, Function.update Qs m Q, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := H j hj
      simp only [Function.update_of_ne hj.ne]
      refine ⟨g1, g2, g3, g4, g5, fun i hi => ?_⟩
      rw [Function.update_of_ne (by omega)]
      exact g6 i hi
    · simp only [Function.update_self]
      have hprod : ∀ i < j, (A - (cs i : 𝓞 F)) * (B - (cs i : 𝓞 F)) ∣ y := fun i hi =>
        (Finset.dvd_prod_of_mem (fun i => (A - (cs i : 𝓞 F)) * (B - (cs i : 𝓞 F)))
          (Finset.mem_range.mpr hi)).trans (dvd_mul_left _ (D * (A - B)))
      refine ⟨h1, h2, h3, fun hDQ => h4 ?_, fun hQ => h4 ?_, fun i hi => ⟨fun hQ => h4 ?_,
        fun hQ => h4 ?_⟩⟩
      · exact Q.asIdeal.mem_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hDQ
      · exact Q.asIdeal.mem_of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hQ
      · rw [Function.update_of_ne hi.ne] at hQ
        exact Q.asIdeal.mem_of_dvd ((dvd_mul_right _ _).trans (hprod i hi)) hQ
      · rw [Function.update_of_ne hi.ne] at hQ
        exact Q.asIdeal.mem_of_dvd ((dvd_mul_left _ _).trans (hprod i hi)) hQ

/-- The valuation argument at the largest index where two exponent vectors differ. -/
private theorem pow_eq_of_val {M : Type*} [LinearOrderedCommGroupWithZero M] {m : ℕ}
    (α β : Fin m → M) (j : Fin m) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (hlt : ∀ i < j, α i = 1 ∧ β i = 1) (hβj : β j = 1) (hαj : α j < 1)
    (p q : Fin m → ℕ) (hpq : ∀ i, j < i → p i = q i)
    (H : (∏ i, α i ^ p i) * (∏ i, β i ^ q i) = (∏ i, β i ^ p i) * (∏ i, α i ^ q i)) :
    p j = q j := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at H
  have hrest : ∏ i ∈ Finset.univ.erase j, (α i ^ p i * β i ^ q i) =
      ∏ i ∈ Finset.univ.erase j, (β i ^ p i * α i ^ q i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
    · simp [(hlt i h).1, (hlt i h).2]
    · rw [hpq i h, mul_comm]
  have hW : ∏ i ∈ Finset.univ.erase j, (β i ^ p i * α i ^ q i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (pow_ne_zero _ (hβ i)) (pow_ne_zero _ (hα i))
  rw [hrest, hβj, one_pow, one_pow, mul_one, one_mul] at H
  exact (pow_right_strictAnti₀ (zero_lt_iff.mpr (hα j)) hαj).injective (mul_right_cancel₀ hW H)

theorem exists_independent (F : Type*) [Field F] [NumberField F] (a b : F) (hab : a ≠ b) (m : ℕ) :
    ∃ c : Fin m → ℚ, (∀ i, algebraMap ℚ F (c i) ≠ a ∧ algebraMap ℚ F (c i) ≠ b) ∧
      ∀ p q : Fin m → ℕ,
        (∏ i, (a - algebraMap ℚ F (c i)) ^ p i) * (∏ i, (b - algebraMap ℚ F (c i)) ^ q i) =
          (∏ i, (b - algebraMap ℚ F (c i)) ^ p i) * (∏ i, (a - algebraMap ℚ F (c i)) ^ q i) →
        p = q := by
  classical
  have halg : ∀ x : F, IsAlgebraic ℤ x := fun x =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨D₁, A₁, hD₁, hA₁⟩ := IsAlgebraic.exists_nsmul_eq (𝓞 F) (halg a)
  obtain ⟨D₂, B₁, hD₂, hB₁⟩ := IsAlgebraic.exists_nsmul_eq (𝓞 F) (halg b)
  set ι := algebraMap (𝓞 F) F
  have hinj : Function.Injective ι := IsFractionRing.injective (𝓞 F) F
  set D : ℕ := D₁ * D₂
  set A : 𝓞 F := (D₂ : 𝓞 F) * A₁
  set B : 𝓞 F := (D₁ : 𝓞 F) * B₁
  have hD : D ≠ 0 := mul_ne_zero hD₁ hD₂
  have hDF : (D : F) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hA : ι A = (D : F) * a := by
    simp only [A, D, map_mul, map_natCast, ← hA₁, nsmul_eq_mul, Nat.cast_mul]; ring
  have hB : ι B = (D : F) * b := by
    simp only [B, D, map_mul, map_natCast, ← hB₁, nsmul_eq_mul, Nat.cast_mul]; ring
  have hAB : A - B ≠ 0 := by
    intro H
    apply hab
    have := congrArg ι (sub_eq_zero.mp H)
    rw [hA, hB] at this
    exact mul_left_cancel₀ hDF this
  have hD0 : (D : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hD
  obtain ⟨cs, Qs, H⟩ := exists_seq A B (D : 𝓞 F) hAB hD0 m
  set c : Fin m → ℚ := fun i => (cs i : ℚ) / D
  have ha : ∀ i, a - algebraMap ℚ F (c i) = ι (A - (cs i : 𝓞 F)) / D := by
    intro i
    rw [map_sub, hA, map_intCast]
    simp only [c, map_div₀, map_intCast, map_natCast]
    field_simp
  have hb : ∀ i, b - algebraMap ℚ F (c i) = ι (B - (cs i : 𝓞 F)) / D := by
    intro i
    rw [map_sub, hB, map_intCast]
    simp only [c, map_div₀, map_intCast, map_natCast]
    field_simp
  refine ⟨c, fun i => ⟨fun h => ?_, fun h => ?_⟩, fun p q hrel => ?_⟩
  · have := ha i
    rw [h, sub_self, eq_comm, div_eq_zero_iff, map_eq_zero_iff ι hinj] at this
    exact (H i i.2).2.1 (this.resolve_right hDF)
  · have := hb i
    rw [h, sub_self, eq_comm, div_eq_zero_iff, map_eq_zero_iff ι hinj] at this
    exact (H i i.2).2.2.1 (this.resolve_right hDF)
  by_contra hne
  have hS : (Finset.univ.filter fun i => p i ≠ q i).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, by simp [hi]⟩
  set j := Finset.max' _ hS
  have hj : p j ≠ q j := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
  have hgt : ∀ i, j < i → p i = q i := fun i hi => by
    by_contra h'
    exact absurd (Finset.le_max' _ i (by simp [h'])) (not_le.mpr hi)
  apply hj
  obtain ⟨-, -, -, hDQ, -, -⟩ := H j j.2
  set v := (Qs j).valuation F
  have hv1 : ∀ x : 𝓞 F, x ∉ (Qs j).asIdeal → v (ι x) = 1 := fun x hx => by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (HeightOneSpectrum.intValuation_le_one _ _)
      (not_lt.mp (mt (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mp hx))
  have hv0 : ∀ x : 𝓞 F, x ≠ 0 → v (ι x) ≠ 0 := fun x hx => by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_ne_zero _ _ hx
  have hvlt : ∀ x : 𝓞 F, x ∈ (Qs j).asIdeal → v (ι x) < 1 := fun x hx => by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem _ _).mpr hx
  have hvD : ∀ x : 𝓞 F, v (ι x / D) = v (ι x) := fun x => by
    rw [map_div₀, show (D : F) = ι (D : 𝓞 F) from (map_natCast ι D).symm, hv1 _ hDQ, div_one]
  have hrel' := congrArg v hrel
  simp only [map_mul, map_prod, map_pow] at hrel'
  refine pow_eq_of_val (fun i => v (a - algebraMap ℚ F (c i)))
    (fun i => v (b - algebraMap ℚ F (c i))) j (fun i => ?_) (fun i => ?_) (fun i hi => ?_) ?_ ?_
    p q hgt hrel'
  · simp only [ha, hvD]; exact hv0 _ (H i i.2).2.1
  · simp only [hb, hvD]; exact hv0 _ (H i i.2).2.2.1
  · obtain ⟨h1, h2⟩ := (H j j.2).2.2.2.2.2 i (Fin.lt_iff_val_lt_val.mp hi)
    simp only [ha, hb, hvD]
    exact ⟨hv1 _ h1, hv1 _ h2⟩
  · simp only [hb, hvD]
    refine hv1 _ fun hBQ => (H j j.2).2.2.2.2.1 ?_
    have := (Qs j).asIdeal.sub_mem (H j j.2).1 hBQ
    rwa [sub_sub_sub_cancel_right] at this
  · simp only [ha, hvD]
    exact hvlt _ (H j j.2).1

end KLOS.Link.NF

end
