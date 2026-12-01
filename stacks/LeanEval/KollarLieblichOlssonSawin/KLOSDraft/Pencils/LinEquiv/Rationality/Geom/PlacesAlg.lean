module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring

set_option maxSynthPendingDepth 3

/-!
# Places of a function field of transcendence degree one (pure field theory)

* `KLOS.Rat.rank_one`: a valuation subring of `F ⊇ k` (`trdeg_k F = 1`) cannot contain `π ≠ 0`
  infinitely divisible by a non-unit `y` (Abhyankar's inequality, rank `≤ 1`).
* `KLOS.Rat.eq_of_le`: two proper valuation subrings containing `k`, one inside the other, are equal.
* `KLOS.Rat.exists_ne`: there are at least two places.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Rat

section Key

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- Exponent bookkeeping: `α^a β^b < 1` for `α < 1`, `β ≤ α^n` for all `n`, `b ≥ 1`. -/
theorem zpow_mul_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {α β : Γ} (hα0 : α ≠ 0)
    (hα : α < 1) (hβ : ∀ n : ℕ, β ≤ α ^ n) (a : ℤ) (b : ℕ) (hb : 1 ≤ b) :
    α ^ a * β ^ b < 1 := by
  have hβ1 : β ≤ 1 := by simpa using hβ 0
  have hβb : β ^ b ≤ β := pow_le_of_le_one (zero_le') hβ1 (by omega)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · calc α ^ (n : ℤ) * β ^ b ≤ 1 * β := by
          gcongr
          · rw [zpow_natCast]; exact pow_le_one₀ zero_le' hα.le
        _ ≤ α ^ 1 := by simpa using hβ 1
        _ < 1 := by simpa using hα
  · have h1 : β ^ b ≤ α ^ (n + 1) := hβb.trans (hβ _)
    calc α ^ (-(n : ℤ)) * β ^ b ≤ α ^ (-(n : ℤ)) * α ^ (n + 1) := by gcongr
      _ = α := by
          rw [← zpow_natCast, ← zpow_add₀ hα0]; simp
      _ < 1 := hα

/-- Valuation-theoretic core: `y` non-unit in `V`, `π ≠ 0` with `v π ≤ (v y)^n` for all `n`, and
`y, π` algebraically dependent over `k`: contradiction. -/
theorem key_dependence {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    (hk : ∀ a : k, v (algebraMap k F a) ≤ 1)
    (y π : F) (hy0 : y ≠ 0) (hyV : v y < 1) (hπ0 : π ≠ 0)
    (hπ : ∀ n : ℕ, v π ≤ v y ^ n)
    (P : MvPolynomial (Fin 2) k) (hP : P ≠ 0)
    (hPe : MvPolynomial.aeval ![y, π] P = 0) : False := by
  have hS : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  obtain ⟨m₀, hm₀S, hmin⟩ := Finset.exists_min_image P.support (fun m => toLex (m 1, m 0)) hS
  set i₀ := m₀ 0 with hi₀
  set j₀ := m₀ 1 with hj₀
  have ht₀ : y ^ i₀ * π ^ j₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hy0) (pow_ne_zero _ hπ0)
  let r : (Fin 2 →₀ ℕ) → F := fun d => y ^ ((d 0 : ℤ) - i₀) * π ^ ((d 1 : ℤ) - j₀)
  have hr : ∀ d : Fin 2 →₀ ℕ, y ^ (d 0) * π ^ (d 1) = (y ^ i₀ * π ^ j₀) * r d := by
    intro d
    simp only [r]
    have e1 : (y ^ (d 0) : F) = y ^ i₀ * y ^ ((d 0 : ℤ) - i₀) := by
      rw [← zpow_natCast, ← zpow_natCast y i₀, ← zpow_add₀ hy0]; congr 1; ring
    have e2 : (π ^ (d 1) : F) = π ^ j₀ * π ^ ((d 1 : ℤ) - j₀) := by
      rw [← zpow_natCast, ← zpow_natCast π j₀, ← zpow_add₀ hπ0]; congr 1; ring
    rw [e1, e2]; ring
  have hsum : ∑ d ∈ P.support, algebraMap k F (P.coeff d) * r d = 0 := by
    have h := hPe
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at h
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have h2 : (y ^ i₀ * π ^ j₀) * ∑ d ∈ P.support, algebraMap k F (P.coeff d) * r d = 0 := by
      rw [Finset.mul_sum, ← h]
      exact Finset.sum_congr rfl fun d _ => by rw [hr d]; ring
    exact (mul_eq_zero.mp h2).resolve_left ht₀
  rw [← Finset.add_sum_erase _ _ hm₀S] at hsum
  have hr0 : r m₀ = 1 := by simp [r, hi₀, hj₀]
  rw [hr0, mul_one] at hsum
  have hc0 : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀S
  have hv1 : v (algebraMap k F (P.coeff m₀)) = 1 := by
    refine le_antisymm (hk _) ?_
    have h1 : v (algebraMap k F (P.coeff m₀)) * v (algebraMap k F (P.coeff m₀)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc0]; simp
    have h2 := hk (P.coeff m₀)⁻¹
    by_contra hlt
    push Not at hlt
    have : v (algebraMap k F (P.coeff m₀)) * v (algebraMap k F (P.coeff m₀)⁻¹) < 1 := by
      calc _ ≤ v (algebraMap k F (P.coeff m₀)) * 1 := by gcongr
        _ < 1 := by simpa using hlt
    exact absurd h1 this.ne
  have hlt : v (∑ d ∈ P.support.erase m₀, algebraMap k F (P.coeff d) * r d) < 1 := by
    refine Valuation.map_sum_lt v one_ne_zero fun d hd => ?_
    obtain ⟨hdne, hdS⟩ := Finset.mem_erase.mp hd
    have hle := hmin d hdS
    have hα0 : v y ≠ 0 := by simpa using hy0
    have hlt' : j₀ < d 1 ∨ (j₀ = d 1 ∧ i₀ < d 0) := by
      have hne : (j₀, i₀) ≠ (d 1, d 0) := fun h => hdne (by
        ext i; fin_cases i
        · simpa using (Prod.mk.inj h).2.symm
        · simpa using (Prod.mk.inj h).1.symm)
      have hle' := Prod.Lex.le_iff.mp hle
      simp only [ofLex_toLex] at hle'
      rcases hle' with h | ⟨h1, h2⟩
      · exact Or.inl h
      · rcases h2.lt_or_eq with h2 | h2
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (by rw [h1, h2]) hne
    have hrv : v (r d) < 1 := by
      simp only [r, map_mul, map_zpow₀]
      rcases hlt' with h | ⟨h1, h2⟩
      · have := zpow_mul_lt_one hα0 hyV hπ ((d 0 : ℤ) - i₀) (d 1 - j₀) (by omega)
        have e : (v π) ^ ((d 1 : ℤ) - j₀) = (v π) ^ (d 1 - j₀) := by
          rw [← zpow_natCast]; congr 1; omega
        rw [e]; exact this
      · have e : (v π) ^ ((d 1 : ℤ) - j₀) = 1 := by rw [h1]; simp
        rw [e, mul_one]
        have e2 : v y ^ ((d 0 : ℤ) - i₀) = v y ^ (d 0 - i₀) := by
          rw [← zpow_natCast]; congr 1; omega
        rw [e2]
        exact pow_lt_one₀ zero_le' hyV (by omega)
    calc v (algebraMap k F (P.coeff d) * r d) = v (algebraMap k F (P.coeff d)) * v (r d) :=
          map_mul _ _ _
      _ ≤ 1 * v (r d) := by gcongr; exact hk _
      _ < 1 := by simpa using hrv
  have : algebraMap k F (P.coeff m₀) = -∑ d ∈ P.support.erase m₀, algebraMap k F (P.coeff d) * r d :=
    eq_neg_of_add_eq_zero_left hsum
  rw [this, Valuation.map_neg] at hv1
  exact absurd hv1 hlt.ne

/-- Any two elements of a field of transcendence degree one over `k` are algebraically dependent. -/
theorem exists_dep (htr : Algebra.trdeg k F = 1) (y π : F) :
    ∃ P : MvPolynomial (Fin 2) k, P ≠ 0 ∧ MvPolynomial.aeval ![y, π] P = 0 := by
  by_contra hcon
  push Not at hcon
  have hind : AlgebraicIndependent k ![y, π] := by
    rw [algebraicIndependent_iff_injective_aeval]
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hne
    exact hcon P hne hP
  have := hind.lift_cardinalMk_le_trdeg
  rw [htr] at this
  simp at this

/-- Two proper valuation subrings containing `k`, one inside the other, coincide
(rank `≤ 1`; `trdeg_k F = 1`). -/
theorem eq_of_le (htr : Algebra.trdeg k F = 1) (V V' : ValuationSubring F) (hV' : V' ≠ ⊤)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (h : V ≤ V') : V = V' := by
  by_contra hne
  obtain ⟨x, hxV', hxV⟩ : ∃ x ∈ V', x ∉ V := by
    by_contra hcon
    push Not at hcon
    exact hne (le_antisymm h hcon)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ V' := by
    by_contra hcon
    push Not at hcon
    exact hV' (top_unique fun w _ => hcon w)
  have hx0 : x ≠ 0 := fun h0 => hxV (h0 ▸ V.zero_mem)
  have hw0 : w ≠ 0 := fun h0 => hw (h0 ▸ V'.zero_mem)
  set y := x⁻¹ with hy
  set π := w⁻¹ with hπdef
  have hv := V.valuation
  have hxv : 1 < V.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hxV
  have hyv : V.valuation y < 1 := by
    rw [hy, map_inv₀]; exact inv_lt_one_of_one_lt₀ hxv
  have hπn : ∀ n : ℕ, π * x ^ n ∈ V := by
    intro n
    by_contra hnot
    have h1 : (π * x ^ n)⁻¹ ∈ V := by
      rcases V.mem_or_inv_mem (π * x ^ n) with h | h
      · exact absurd h hnot
      · exact h
    have h2 : w = (π * x ^ n)⁻¹ * x ^ n := by
      rw [mul_inv, hπdef, inv_inv]; field_simp
    exact hw (by rw [h2]; exact V'.toSubring.mul_mem (h h1) (V'.toSubring.pow_mem hxV' n))
  have hπ : ∀ n : ℕ, V.valuation π ≤ V.valuation y ^ n := by
    intro n
    have := (ValuationSubring.valuation_le_one_iff V _).mpr (hπn n)
    rw [map_mul, map_pow] at this
    have hxn : V.valuation x ^ n ≠ 0 := pow_ne_zero _ (by simpa using hx0)
    calc V.valuation π = V.valuation π * V.valuation x ^ n * (V.valuation x ^ n)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hxn, mul_one]
      _ ≤ 1 * (V.valuation x ^ n)⁻¹ := by gcongr
      _ = V.valuation y ^ n := by rw [one_mul, hy, map_inv₀, inv_pow]
  obtain ⟨P, hP0, hPe⟩ := exists_dep htr y π
  exact key_dependence V.valuation (fun a => (V.valuation_le_one_iff _).mpr (hk a)) y π (inv_ne_zero hx0) hyv
    (inv_ne_zero hw0) hπ P hP0 hPe

open Polynomial in
/-- A transcendental `u` has a valuation subring of `F` containing `k` in which `u` is a non-unit
(Chevalley extension of `k[u]_{(u)}`). -/
theorem exists_valuationSubring_of_transcendental (u : F) (hu : Transcendental k u) :
    ∃ B : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ B) ∧ u⁻¹ ∉ B := by
  classical
  let R := k[X]
  let p : Ideal R := Ideal.span {X}
  have hp : p.IsPrime := (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
  let φ0 : R →+* F := (Polynomial.aeval u).toRingHom
  have hφ0 : Function.Injective φ0 := transcendental_iff_injective.mp hu
  have hunit : ∀ y : p.primeCompl, IsUnit (φ0 y) := by
    intro y
    have : (y : R) ≠ 0 := fun h => y.2 (h ▸ p.zero_mem)
    exact (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff φ0 hφ0).mpr this))
  let φ : Localization.AtPrime p →+* F := IsLocalization.lift hunit
  have hφ : Function.Injective φ := by
    rw [IsLocalization.lift_injective_iff (M := p.primeCompl)]
    intro x y
    rw [hφ0.eq_iff]
    constructor
    · intro h
      exact IsLocalization.injective (Localization.AtPrime p)
        (Ideal.primeCompl_le_nonZeroDivisors p) h
    · intro h; rw [h]
  have hrr : Function.Injective φ.rangeRestrict := fun a b h => hφ (congrArg Subtype.val h)
  let e : Localization.AtPrime p ≃+* φ.range :=
    RingEquiv.ofBijective φ.rangeRestrict ⟨hrr, φ.rangeRestrict_surjective⟩
  haveI hloc : IsLocalRing φ.range := e.isLocalRing
  let A : LocalSubring F := { toSubring := φ.range, isLocalRing := hloc }
  obtain ⟨B, hAB⟩ := LocalSubring.exists_le_valuationSubring A
  have hkA : ∀ a : k, algebraMap k F a ∈ φ.range := fun a =>
    ⟨algebraMap R _ (Polynomial.C a), by
      rw [show φ (algebraMap R _ (Polynomial.C a)) = φ0 (Polynomial.C a) from
        IsLocalization.lift_eq hunit _]; exact Polynomial.aeval_C u a⟩
  have hXmem : u ∈ φ.range := ⟨algebraMap R _ Polynomial.X, by
    rw [show φ (algebraMap R _ Polynomial.X) = φ0 Polynomial.X from
      IsLocalization.lift_eq hunit _]; exact Polynomial.aeval_X u⟩
  refine ⟨B, fun a => hAB.1 (hkA a), fun hB => ?_⟩
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ isAlgebraic_zero)
  have hunitB : IsUnit (Subring.inclusion hAB.1 (⟨u, hXmem⟩ : A.toSubring)) :=
    isUnit_iff_exists_inv.mpr ⟨⟨u⁻¹, hB⟩, Subtype.ext (mul_inv_cancel₀ hu0)⟩
  have hunitA : IsUnit (⟨u, hXmem⟩ : A.toSubring) := hAB.2.1 _ hunitB
  have hea : e (algebraMap R _ Polynomial.X) = (⟨u, hXmem⟩ : φ.range) := by
    apply Subtype.ext
    show φ (algebraMap R _ Polynomial.X) = u
    rw [show φ (algebraMap R _ Polynomial.X) = φ0 Polynomial.X from
      IsLocalization.lift_eq hunit _]; exact Polynomial.aeval_X u
  have : IsUnit (algebraMap R (Localization.AtPrime p) Polynomial.X) := by
    have h2 := hunitA.map e.symm
    rwa [show e.symm (⟨u, hXmem⟩ : φ.range) = algebraMap R _ Polynomial.X from
      (e.symm_apply_eq.mpr hea.symm)] at h2
  have hXp : (Polynomial.X : R) ∈ p.primeCompl :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p _).mp this
  exact hXp (Ideal.mem_span_singleton_self _)

/-- Elements algebraic over `k` lie in every valuation subring containing `k`. -/
theorem mem_of_isAlgebraic (V : ValuationSubring F) (hk : ∀ a : k, algebraMap k F a ∈ V) (w : F)
    (hw : IsAlgebraic k w) : w ∈ V := by
  letI : Algebra k V := RingHom.toAlgebra ((algebraMap k F).codRestrict V.toSubring hk)
  haveI : IsScalarTower k V F := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  have : IsIntegral V w := hw.isIntegral.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := F)).mp this
  rw [← hy]; exact y.2

/-- A proper valuation subring containing `k` is not the only one. -/
theorem exists_ne (V : ValuationSubring F) (hV0 : V ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ V) :
    ∃ V' : ValuationSubring F, V' ≠ ⊤ ∧ (∀ a : k, algebraMap k F a ∈ V') ∧ V' ≠ V := by
  obtain ⟨w, hw⟩ : ∃ w, w ∉ V := by
    by_contra hcon
    push Not at hcon
    exact hV0 (top_unique fun w _ => hcon w)
  have hwt : Transcendental k w := fun hal => hw (mem_of_isAlgebraic V hk w hal)
  obtain ⟨B, hBk, hB⟩ := exists_valuationSubring_of_transcendental w hwt
  have hwV : w⁻¹ ∈ V := (V.mem_or_inv_mem w).resolve_left hw
  refine ⟨B, fun h => hB (h ▸ trivial), hBk, fun h => hB (h ▸ hwV)⟩

end Key

end KLOS.Rat

end
