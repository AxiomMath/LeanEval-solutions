module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.TotientEulerFactors

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Squarefree polynomial quotient characters have prime-to-characteristic finite order. -/
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]

/-- The characteristic divides the cardinality of a finite field. -/
theorem characteristic_dvd_natCard {p : ℕ} [CharP F p] : p ∣ Nat.card F := by
  let := Fintype.ofFinite F
  apply (CharP.cast_eq_zero_iff F p _).mp
  simpa only [Nat.card_eq_fintype_card] using FiniteField.cast_card_eq_zero F

/-- Every positive-degree local unit count is prime to the characteristic. -/
theorem characteristic_coprime_card_pow_sub_one {p : ℕ} [Fact p.Prime] [CharP F p]
    {d : ℕ} (hd : 0< d) : Nat.Coprime p (Nat.card F ^ d-1) := by
  apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
  intro hbad
  have hpow : p ∣ Nat.card F ^ d := dvd_pow (characteristic_dvd_natCard (F := F)) (Nat.ne_of_gt hd)
  have hpos : 1≤ Nat.card F ^ d := Nat.one_le_pow d _ Nat.card_pos
  have h1 : p ∣ 1 := by
    simpa only [Nat.sub_sub_self hpos] using Nat.dvd_sub hpow hbad
  exact (Fact.out : p.Prime).not_dvd_one h1

/-- Squarefree Euler totients are prime to the characteristic, also for the unit modulus. -/
theorem characteristic_coprime_polynomialTotient_squarefree {p : ℕ} [Fact p.Prime] [CharP F p]
    {C : F[X]} (hC : C.Monic) (hsC : Squarefree C) : Nat.Coprime p (polynomialTotient C) := by
  rw [polynomialTotient_squarefree_monic hC hsC,Nat.coprime_prod_right_iff]
  intro P hP
  have hprops := (Polynomial.mem_normalizedFactors_iff hC.ne_zero).mp (Multiset.mem_toFinset.mp hP)
  have hd : 0< P.natDegree := Nat.pos_of_ne_zero
    ((not_congr hprops.2.1.natDegree_eq_zero).mpr hprops.1.ne_one)
  exact characteristic_coprime_card_pow_sub_one (F := F) hd

/-- The full unit group of a squarefree quotient has order prime to the characteristic. -/
theorem characteristic_coprime_card_units_squarefree {p : ℕ} [Fact p.Prime] [CharP F p]
    {C : F[X]} (hC : C.Monic) (hsC : Squarefree C) :
    Nat.Coprime p (Nat.card (AdjoinRoot C)ˣ) :=
  characteristic_coprime_polynomialTotient_squarefree hC hsC

/-- Every quotient character is annihilated by the full unit-group order. -/
theorem polynomial_mulChar_pow_card_units {C : F[X]} (hC : C.Monic)
    (χ : MulChar (AdjoinRoot C) ℂ) : χ^(Nat.card (AdjoinRoot C)ˣ)=1 := by
  let : FiniteDimensional F (AdjoinRoot C) := (AdjoinRoot.powerBasis hC.ne_zero).finite
  let : Finite (AdjoinRoot C) := Module.finite_of_finite F
  let := Fintype.ofFinite (AdjoinRoot C)ˣ
  simpa only [Nat.card_eq_fintype_card] using MulChar.pow_card_eq_one χ

/-- Unit values are roots of unity of the unit-group order. -/
theorem polynomial_mulChar_unit_pow_card_units {C : F[X]} (hC : C.Monic)
    (χ : MulChar (AdjoinRoot C) ℂ) (u : (AdjoinRoot C)ˣ) :
    χ (u : AdjoinRoot C)^(Nat.card (AdjoinRoot C)ˣ)=1 := by
  have h := congrArg (fun ψ : MulChar (AdjoinRoot C) ℂ => ψ (u : AdjoinRoot C))
    (polynomial_mulChar_pow_card_units hC χ)
  simpa only [MulChar.pow_apply_coe,MulChar.one_apply u.isUnit] using h

/-- Zero extension is preserved: every residue value is zero or a root of unity. -/
theorem polynomial_mulChar_zero_or_pow_card_units {C : F[X]} (hC : C.Monic)
    (χ : MulChar (AdjoinRoot C) ℂ) (x : AdjoinRoot C) :
    χ x=0 ∨ χ x^(Nat.card (AdjoinRoot C)ˣ)=1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u,rfl⟩ := hx
    exact Or.inr (polynomial_mulChar_unit_pow_card_units hC χ u)
  · exact Or.inl (χ.map_nonunit hx)

/-- A canonical positive prime-to-p exponent works simultaneously for all character values. -/
theorem squarefree_mulChar_tame_exponent {p : ℕ} [Fact p.Prime] [CharP F p]
    {C : F[X]} (hC : C.Monic) (hsC : Squarefree C) (χ : MulChar (AdjoinRoot C) ℂ) :
    ∃ N : ℕ, 0< N ∧ Nat.Coprime p N ∧ χ^N=1 ∧
      (∀ u : (AdjoinRoot C)ˣ, χ (u : AdjoinRoot C)^N=1) ∧
      ∀ x : AdjoinRoot C, χ x=0 ∨ χ x^N=1 := by
  refine ⟨Nat.card (AdjoinRoot C)ˣ,polynomialTotient_pos hC.ne_zero,
    characteristic_coprime_card_units_squarefree hC hsC,polynomial_mulChar_pow_card_units hC χ,
    polynomial_mulChar_unit_pow_card_units hC χ,polynomial_mulChar_zero_or_pow_card_units hC χ⟩

/-- The exact character order divides the unit-group order. -/
theorem polynomial_mulChar_orderOf_dvd_card_units {C : F[X]} (hC : C.Monic)
    (χ : MulChar (AdjoinRoot C) ℂ) : orderOf χ ∣ Nat.card (AdjoinRoot C)ˣ :=
  orderOf_dvd_of_pow_eq_one (polynomial_mulChar_pow_card_units hC χ)

/-- The exact order of a quotient character is positive. -/
theorem polynomial_mulChar_orderOf_pos {C : F[X]} (hC : C.Monic)
    (χ : MulChar (AdjoinRoot C) ℂ) : 0< orderOf χ := by
  apply orderOf_pos_iff.mpr
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Nat.card (AdjoinRoot C)ˣ,polynomialTotient_pos hC.ne_zero,polynomial_mulChar_pow_card_units hC χ⟩

/-- A squarefree character's exact order is prime to the characteristic. -/
theorem characteristic_coprime_orderOf_squarefree_mulChar {p : ℕ} [Fact p.Prime] [CharP F p]
    {C : F[X]} (hC : C.Monic) (hsC : Squarefree C) (χ : MulChar (AdjoinRoot C) ℂ) :
    Nat.Coprime p (orderOf χ) :=
  (characteristic_coprime_card_units_squarefree hC hsC).of_dvd_right
    (polynomial_mulChar_orderOf_dvd_card_units hC χ)

/-- Nonprincipal squarefree characters give a genuinely nontrivial tame order for Kummer theory. -/
theorem squarefree_nonprincipal_mulChar_tame_order {p : ℕ} [Fact p.Prime] [CharP F p]
    {C : F[X]} (hC : C.Monic) (hsC : Squarefree C)
    (χ : MulChar (AdjoinRoot C) ℂ) (hχ : χ≠1) :
    1< orderOf χ ∧ Nat.Coprime p (orderOf χ) ∧ χ^(orderOf χ)=1 ∧
      ∃ u : (AdjoinRoot C)ˣ, χ (u : AdjoinRoot C)≠1 := by
  have hpos := polynomial_mulChar_orderOf_pos hC χ
  have hne : orderOf χ≠1 := fun h => hχ (orderOf_eq_one_iff.mp h)
  refine ⟨by omega,characteristic_coprime_orderOf_squarefree_mulChar hC hsC χ,
    pow_orderOf_eq_one χ,?_⟩
  by_contra hn
  apply hχ
  apply MulChar.eq_one_iff.mpr
  simpa only [not_exists,not_not] using hn

/-- The unit modulus has only the principal character; no zero-map lemma is used. -/
theorem polynomial_mulChar_eq_one_modulus_one (χ : MulChar (AdjoinRoot (1 : F[X])) ℂ) : χ=1 := by
  have h := polynomial_mulChar_pow_card_units (monic_one : (1 : F[X]).Monic) χ
  change χ^(polynomialTotient (1 : F[X]))=1 at h
  simpa only [polynomialTotient_one,pow_one] using h

end
end ChowlaAndTwinPrimeOverFqT
