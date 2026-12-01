module

public import LeanEval.AbsoluteProfiniteRigidity.D1.CoefficientRings
public import LeanEval.AbsoluteProfiniteRigidity.D1.GaloisRigidity
public import LeanEval.AbsoluteProfiniteRigidity.D1.GlobalCharacter.QuadraticField
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# D1 node GLB (helper): local facts about the completions `𝓞_v`

Blueprint node GLB (helper). Main results: `uncountable_of_profDomain`, `approx_integer`, `local_square`, `exists_two_homs`. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Section 4 (Theorem 4.8, Lemma 4.9 on places).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain

/-- A profinite domain is uncountable. -/
theorem uncountable_of_profDomain (A : Type) [CommRing A] [TopologicalSpace A] [ProfDomain A] :
    Uncountable A := by
  haveI := ProfDomain.topRing (A := A)
  haveI := ProfDomain.compact (A := A)
  haveI := ProfDomain.t2 (A := A)
  haveI := ProfDomain.charZero (A := A)
  by_contra hA
  haveI : Countable A := not_uncountable_iff.1 hA
  haveI : BaireSpace A := inferInstance
  obtain ⟨a, ha⟩ := nonempty_interior_of_iUnion_of_closed (f := fun a : A => ({a} : Set A))
    (fun a => isClosed_singleton) (by ext x; simp)
  have hopen : IsOpen ({a} : Set A) := by
    obtain ⟨x, hx⟩ := ha
    have : x = a := by simpa using interior_subset hx
    subst this
    have : interior ({x} : Set A) = {x} :=
      Set.Subset.antisymm interior_subset (by simpa using hx)
    rw [← this]; exact isOpen_interior
  have h0 : IsOpen ({0} : Set A) := by
    have := hopen.preimage (continuous_id.add (continuous_const (y := a)))
    convert this using 1
    ext x; simp
  haveI := discreteTopology_of_isOpen_singleton_zero h0
  haveI := finite_of_compact_of_discrete (X := A)
  exact not_finite A

/-- A point of the completion `K_v` of valuation at most `1` is approximated by an element of `𝓞` to within valuation `< 1`. -/
theorem approx_integer (v : HeightOneSpectrum 𝓞) (w : v.adicCompletion KK) (hw : Valued.v w ≤ 1) :
    ∃ a : 𝓞, Valued.v ((algebraMap 𝓞 (v.adicCompletion KK) a) - w) < 1 := by
  have hnhds : {z : v.adicCompletion KK | Valued.v (z - w) < 1} ∈ nhds w := by
    rw [Valued.mem_nhds]
    refine ⟨1, ?_⟩
    intro y hy
    simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hy
    have h2 : Valued.v.restrict (y - w) < Valued.v.restrict 1 := by simpa using hy
    simpa using (Valuation.restrict_lt_iff _).1 h2
  obtain ⟨_, hy, ⟨y, rfl⟩⟩ := mem_closure_iff_nhds.1
    ((HeightOneSpectrum.denseRange_algebraMap (R := 𝓞) (K := KK) v) w) _ hnhds
  have hyv : Valued.v (algebraMap KK (v.adicCompletion KK) y) ≤ 1 := by
    have : algebraMap KK (v.adicCompletion KK) y =
        (algebraMap KK (v.adicCompletion KK) y - w) + w := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le hy.le hw)
  have hval : ∀ z : KK, Valued.v (algebraMap KK (v.adicCompletion KK) z) = v.valuation KK z := by
    intro z
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := 𝓞) (v := v) z
  have hy1 : v.valuation KK y ≤ 1 := by rw [← hval]; exact hyv
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hy1 1
  refine ⟨a, ?_⟩
  have e : algebraMap 𝓞 (v.adicCompletion KK) a - w =
      algebraMap KK (v.adicCompletion KK) (algebraMap 𝓞 KK a - y) +
        (algebraMap KK (v.adicCompletion KK) y - w) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hy)
  rw [hval]
  simpa using ha

/-- For a prime `p ≡ 1 mod 3` there is an integer `z` with `p ∣ z² + z + 1`. -/
theorem exists_cube_root_unity_int (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) :
    ∃ z : ℤ, (p : ℤ) ∣ z ^ 2 + z + 1 := by
  haveI := Fact.mk hp
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]; omega
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have h1 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have h2 : g ≠ 1 := by
    intro h; rw [h, orderOf_one] at hg; omega
  set ζ : ZMod p := (g : ZMod p) with hζ
  have hζ1 : ζ - 1 ≠ 0 := by
    intro h
    apply h2
    ext
    simpa [hζ, sub_eq_zero] using h
  have hζ3 : ζ ^ 3 = 1 := by
    have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h1
    simpa using this
  have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
  have hz : ζ ^ 2 + ζ + 1 = 0 := (mul_eq_zero.1 this).resolve_left hζ1
  refine ⟨(ZMod.cast ζ : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simpa using hz


/-- For a prime `p ≡ 1 mod 3` there is a place `v` such that any integer that is a square in `K_v` is a square mod `p`. -/
theorem local_square (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 1) :
    ∃ v : HeightOneSpectrum 𝓞, ∀ (d : ℤ) (w : v.adicCompletion KK),
      w ^ 2 = (d : v.adicCompletion KK) → IsSquare (d : ZMod p) := by
  haveI := Fact.mk hp
  obtain ⟨z, hz⟩ := exists_cube_root_unity_int p hp h3
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞)
    (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ 𝓞).injective_int]
      exact bot_le)
  have hmem : ∀ n : ℤ, (n : 𝓞) ∈ Q ↔ (p : ℤ) ∣ n := by
    intro n
    have := SetLike.ext_iff.1 hQ n
    simpa [Ideal.mem_span_singleton, Ideal.mem_comap] using this
  have hQne : Q ≠ ⊥ := by
    intro h
    have := (hmem p).2 dvd_rfl
    rw [h] at this
    simp at this
    exact hp.ne_zero this
  let v : HeightOneSpectrum 𝓞 := ⟨Q, hQmax.isPrime, hQne⟩
  refine ⟨v, fun d w hw => ?_⟩
  have hint : ∀ r : 𝓞, Valued.v (algebraMap 𝓞 (v.adicCompletion KK) r) ≤ 1 := fun r =>
    (HeightOneSpectrum.mem_adicCompletionIntegers 𝓞 KK v).1
      (HeightOneSpectrum.coe_mem_adicCompletionIntegers (K := KK) v r)
  have hd1 : Valued.v (d : v.adicCompletion KK) ≤ 1 := by
    simpa using hint (d : 𝓞)
  have hwle : Valued.v w ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have h1 : Valued.v w ^ 2 ≤ 1 := by rw [← map_pow, hw]; exact hd1
    have h2 : 1 < Valued.v w ^ 2 := one_lt_pow' hlt two_ne_zero
    exact absurd h2 (not_lt.2 h1)
  obtain ⟨a, ha⟩ := approx_integer v w hwle
  have hx : ((d : 𝓞) - a ^ 2) ∈ Q := by
    have key := HeightOneSpectrum.valuation_lt_one_iff_mem (K := KK) v ((d : 𝓞) - a ^ 2)
    have key2 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := KK) (v := v)
      ((d : 𝓞) - a ^ 2)
    have e : algebraMap 𝓞 (v.adicCompletion KK) ((d : 𝓞) - a ^ 2) =
        (w - algebraMap 𝓞 (v.adicCompletion KK) a) * (w + algebraMap 𝓞 (v.adicCompletion KK) a) := by
      simp only [map_sub, map_pow, map_intCast]
      rw [← hw]; ring
    have hlt : Valued.v (algebraMap 𝓞 (v.adicCompletion KK) ((d : 𝓞) - a ^ 2)) < 1 := by
      rw [e, map_mul]
      have h1 : Valued.v (w - algebraMap 𝓞 (v.adicCompletion KK) a) < 1 := by
        rw [Valuation.map_sub_swap]; exact ha
      have h2 : Valued.v (w + algebraMap 𝓞 (v.adicCompletion KK) a) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le hwle (hint a))
      calc _ ≤ Valued.v (w - algebraMap 𝓞 (v.adicCompletion KK) a) * 1 := mul_le_mul_right h2 _
        _ < 1 := by simpa using h1
    have : v.valuation KK (algebraMap 𝓞 KK ((d : 𝓞) - a ^ 2)) < 1 := by
      rw [← key2]; exact hlt
    exact (key.1 this)
  -- residue field computation
  haveI := hQmax
  letI : Field (𝓞 ⧸ Q) := Ideal.Quotient.field Q
  obtain ⟨γ, ω, hω, hgen, -⟩ := exists_sqTr_omega
  have hzk : (Ideal.Quotient.mk Q (z : 𝓞)) ^ 2 + Ideal.Quotient.mk Q (z : 𝓞) + 1 = 0 := by
    have := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).2 ((hmem (z ^ 2 + z + 1)).2 hz)
    simpa using this
  have hωk : (Ideal.Quotient.mk Q ω) ^ 2 + Ideal.Quotient.mk Q ω + 1 = 0 := by
    have := congrArg (Ideal.Quotient.mk Q) hω
    simpa using this
  have hprod : (Ideal.Quotient.mk Q ω - Ideal.Quotient.mk Q (z : 𝓞)) *
      (Ideal.Quotient.mk Q ω + Ideal.Quotient.mk Q (z : 𝓞) + 1) = 0 := by
    linear_combination hωk - hzk
  obtain ⟨x0, y0, ha'⟩ := hgen a
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (a - (n : 𝓞)) ∈ Q := by
    rcases mul_eq_zero.1 hprod with h | h
    · refine ⟨x0 + y0 * z, ?_⟩
      have h' : ω - (z : 𝓞) ∈ Q := by
        rw [← Ideal.Quotient.eq]; exact sub_eq_zero.1 h
      have : a - ((x0 + y0 * z : ℤ) : 𝓞) = (y0 : 𝓞) * (ω - (z : 𝓞)) := by
        rw [ha']; push_cast; ring
      rw [this]; exact Q.mul_mem_left _ h'
    · refine ⟨x0 + y0 * (-1 - z), ?_⟩
      have h' : ω + 1 + (z : 𝓞) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; simp only [map_add, map_one, map_intCast, map_natCast] at *; linear_combination h
      have : a - ((x0 + y0 * (-1 - z) : ℤ) : 𝓞) = (y0 : 𝓞) * (ω + 1 + (z : 𝓞)) := by
        rw [ha']; push_cast; ring
      rw [this]; exact Q.mul_mem_left _ h'
  have hfin : ((n ^ 2 - d : ℤ) : 𝓞) ∈ Q := by
    have : ((n ^ 2 - d : ℤ) : 𝓞) = -((d : 𝓞) - a ^ 2) - (a - n) * (a + n) := by
      push_cast; ring
    rw [this]
    exact Q.sub_mem (Q.neg_mem hx) (Q.mul_mem_right _ hn)
  have hdiv := (hmem _).1 hfin
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdiv
  refine ⟨(n : ZMod p), ?_⟩
  push_cast at this
  linear_combination -this


open Polynomial in
/-- At every place `v` there are two distinct ring homomorphisms `𝓞 →+* 𝓞_v`. -/
theorem exists_two_homs (v : HeightOneSpectrum 𝓞) : ∃ σ₁ σ₂ : 𝓞 →+* Av v, σ₁ ≠ σ₂ := by
  obtain ⟨s, hs⟩ := exists_sq_eq_neg_three
  have hirr : Irreducible (X ^ 2 + C ((3 : ℕ) : ℚ) : ℚ[X]) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc]; constructor <;> (try rw [natDegree_add_C]) <;> simp
    · intro r hr
      simp [IsRoot] at hr
      nlinarith [sq_nonneg r]
  have hroot : aeval s (X ^ 2 + C ((3 : ℕ) : ℚ) : ℚ[X]) = 0 := by
    simp; linear_combination hs
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot
    (by apply Polynomial.monic_X_pow_add_C; norm_num)
  have hroot' : aeval (-s) (minpoly ℚ s) = 0 := by
    rw [← hmin]; simp; linear_combination hs
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (L := KK)
    (Algebra.IsAlgebraic.isAlgebraic s) hroot'
  have hint : IsIntegral ℤ s := by
    refine ⟨X ^ 2 + C 3, by apply Polynomial.monic_X_pow_add_C; norm_num, ?_⟩
    simp [eval₂_add]; linear_combination hs
  let s' : 𝓞 := ⟨s, hint⟩
  refine ⟨algebraMap 𝓞 (Av v),
    (algebraMap 𝓞 (Av v)).comp (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv), ?_⟩
  intro h
  have h1 := congrArg (fun f : 𝓞 →+* Av v => f s') h
  have h2 := FaithfulSMul.algebraMap_injective 𝓞 (Av v) h1
  have h3 := congrArg (fun x : 𝓞 => (x : KK)) h2
  have h4 : s = σ s := by
    have := h3
    erw [NumberField.RingOfIntegers.mapRingEquiv_apply] at this
    exact this
  have h5 : s = -s := h4.trans hσ
  have h6 : s = 0 := by linear_combination h5 / 2
  rw [h6] at hs
  norm_num at hs

end AbsoluteProfiniteRigidity.Submission.D1
