import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalTypeI

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Outer sum of Type I reciprocal sums

Defines the row sums `reciprocalTypeIRow` and bounds the full Type I sum using a divisor-count bound (`exists_reciprocalTypeI_bound`).
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]
local instance reciprocalOuterPrimeFact {C : F[X]} (P : polynomialPrimeFactor C) :
    Fact (Irreducible (P : F[X])) := ⟨polynomialPrimeFactor_irreducible C P⟩
local instance reciprocalOuterPrimeFinite {C : F[X]} (P : polynomialPrimeFactor C) :
    Finite (AdjoinRoot (P : F[X])) :=
  finite_quotient_span_polynomial (polynomialPrimeFactor_irreducible C P).ne_zero
local instance reciprocalOuterPrimeFintype {C : F[X]} (P : polynomialPrimeFactor C) :
    Fintype (AdjoinRoot (P : F[X])) := Fintype.ofFinite _

/-- One outer degree of a reciprocal Type I sum, with both original unit restrictions. -/
def reciprocalTypeIRow (C N : F[X]) (ψ : AddChar (AdjoinRoot C) ℂ)
    (b : AdjoinRoot C) (α : F[X] → ℂ) (d k : ℕ) : ℂ :=
  ∑' f : MonicDegree F k, if IsCoprime (C*N) f.val then
    α f.val*reciprocalMonicShellCoprime C N ψ
      (b*Ring.inverse (AdjoinRoot.mk C f.val)) (d-k) else 0

/-- The row is the literal two-factor reciprocal phase on the original coprime support. -/
theorem reciprocalTypeIRow_eq_double_sum (C N : F[X]) (ψ : AddChar (AdjoinRoot C) ℂ)
    (b : AdjoinRoot C) (α : F[X] → ℂ) (d k : ℕ) :
    reciprocalTypeIRow C N ψ b α d k =
      ∑' f : MonicDegree F k, ∑' g : MonicDegree F (d-k),
        if IsCoprime (C*N) (f.val*g.val) then
          α f.val*ψ (b*Ring.inverse (AdjoinRoot.mk C (f.val*g.val))) else 0 := by
  let := Fintype.ofFinite (MonicDegree F k)
  let := Fintype.ofFinite (MonicDegree F (d-k))
  unfold reciprocalTypeIRow reciprocalMonicShellCoprime
  simp only [tsum_fintype]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : IsCoprime (C*N) f.val
  · simp only [hf,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : IsCoprime (C*N) g.val
    · have hfg := hf.mul_right hg
      simp only [hg,hfg,ite_true,map_mul]
      have hu : IsUnit (AdjoinRoot.mk C f.val) :=
        (polynomial_quotient_mk_isUnit_iff_isCoprime C f.val).mpr
          (hf.of_isCoprime_of_dvd_left (dvd_mul_right C N))
      rw [Ring.inverse_mul (Or.inl hu)]
      congr 2
      ring
    · have hfg : ¬IsCoprime (C*N) (f.val*g.val) :=
        fun h => hg (h.of_isCoprime_of_dvd_right (dvd_mul_left g.val f.val))
      simp only [hg,hfg,ite_false,mul_zero]
  · have hfg (g : MonicDegree F (d-k)) : ¬IsCoprime (C*N) (f.val*g.val) :=
      fun h => hf (h.of_isCoprime_of_dvd_right (dvd_mul_right f.val g.val))
    simp only [hf,hfg,ite_false,Finset.sum_const_zero]

/-- Summing an outer degree costs exactly q^k and cancels the long-shell q^(-k). -/
theorem reciprocalTypeIRow_norm_le {C N : F[X]} [Fintype (AdjoinRoot C)]
    (hC : C.Monic) (hsC : Squarefree C) (hN : N.Monic) (hCN : IsCoprime C N)
    (hWeil : ∀ P : polynomialPrimeFactor C, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])))
    {ψ : AddChar (AdjoinRoot C) ℂ} (hψ : ψ.IsPrimitive)
    {b : AdjoinRoot C} (hb : IsUnit b) (α : F[X] → ℂ) (hα : ∀ f, ‖α f‖≤1)
    {d k : ℕ} (hk : k≤ d) :
    ‖reciprocalTypeIRow C N ψ b α d k‖≤
      (Nat.card (monicDivisors N) : ℝ)*
        ((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+
          2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((k : ℝ)+(C.natDegree : ℝ)/2)) := by
  have hq : (0 : ℝ)< Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  let := Fintype.ofFinite (MonicDegree F k)
  rw [reciprocalTypeIRow,tsum_fintype]
  calc
    _ ≤ (Nat.card F : ℝ)^k*((Nat.card (monicDivisors N) : ℝ)*
        ((Nat.card F : ℝ)^(((d-k : ℕ) : ℝ)-C.natDegree)+
          2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((C.natDegree : ℝ)/2))) := by
      calc
        _ ≤ ∑ _f : MonicDegree F k, (Nat.card (monicDivisors N) : ℝ)*
            ((Nat.card F : ℝ)^(((d-k : ℕ) : ℝ)-C.natDegree)+
              2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((C.natDegree : ℝ)/2)) := by
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro f _
          split_ifs with hf
          · rw [norm_mul]
            have hu : IsUnit (AdjoinRoot.mk C f.val) :=
              (polynomial_quotient_mk_isUnit_iff_isCoprime C f.val).mpr
                (hf.of_isCoprime_of_dvd_left (dvd_mul_right C N))
            exact (mul_le_of_le_one_left (norm_nonneg _) (hα f.val)).trans
              (reciprocalMonicShellCoprime_norm_le hC hsC hN hCN hWeil hψ (hb.mul hu.ringInverse) (d-k))
          · simp only [norm_zero]
            positivity
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
            card_monic_natDegree,Nat.cast_pow]
    _ = _ := by
      have hlong : (Nat.card F : ℝ)^k*(Nat.card F : ℝ)^(((d-k : ℕ) : ℝ)-C.natDegree) =
          (Nat.card F : ℝ)^((d : ℝ)-C.natDegree) := by
        rw [←Real.rpow_natCast,←Real.rpow_add hq,Nat.cast_sub hk]
        congr 1
        ring
      have hshort : (Nat.card F : ℝ)^k*(Nat.card F : ℝ)^((C.natDegree : ℝ)/2) =
          (Nat.card F : ℝ)^((k : ℝ)+(C.natDegree : ℝ)/2) := by
        rw [←Real.rpow_natCast,←Real.rpow_add hq]
      calc
        _ = (Nat.card (monicDivisors N) : ℝ)*
            ((Nat.card F : ℝ)^k*(Nat.card F : ℝ)^(((d-k : ℕ) : ℝ)-C.natDegree)+
              2^Fintype.card (polynomialPrimeFactor C)*
                ((Nat.card F : ℝ)^k*(Nat.card F : ℝ)^((C.natDegree : ℝ)/2))) := by ring
        _ = _ := by rw [hlong,hshort]

/-- A finite Type I sum with outer cutoff K, before absorbing the elementary divisor losses. -/
theorem reciprocalTypeI_norm_le {C N : F[X]} [Fintype (AdjoinRoot C)]
    (hC : C.Monic) (hsC : Squarefree C) (hN : N.Monic) (hCN : IsCoprime C N)
    (hWeil : ∀ P : polynomialPrimeFactor C, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])))
    {ψ : AddChar (AdjoinRoot C) ℂ} (hψ : ψ.IsPrimitive)
    {b : AdjoinRoot C} (hb : IsUnit b) (α : F[X] → ℂ) (hα : ∀ f, ‖α f‖≤1)
    {d K : ℕ} (hK : K≤ d) :
    ‖∑ k ∈ Finset.range (K+1), reciprocalTypeIRow C N ψ b α d k‖≤
      (K+1 : ℝ)*(Nat.card (monicDivisors N) : ℝ)*
        ((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+
          2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((K : ℝ)+(C.natDegree : ℝ)/2)) := by
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  calc
    _ ≤ ∑ _k ∈ Finset.range (K+1), (Nat.card (monicDivisors N) : ℝ)*
        ((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+
          2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((K : ℝ)+(C.natDegree : ℝ)/2)) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      have hkK : k≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      apply (reciprocalTypeIRow_norm_le hC hsC hN hCN hWeil hψ hb α hα (hkK.trans hK)).trans
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hq
      exact add_le_add (by exact_mod_cast hkK) le_rfl
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

/-- The squarefree-divisor count controls the local Weil factor. -/
theorem two_pow_primeFactor_card_le_monicDivisors {C : F[X]} (hC : C.Monic) :
    2^Fintype.card (polynomialPrimeFactor C)≤ Nat.card (monicDivisors C) := by
  let := (finite_monicDivisors hC.ne_zero).fintype
  have he : 2^Fintype.card (polynomialPrimeFactor C) =
      Nat.card {D : monicDivisors C // Squarefree D.val} := by
    rw [Nat.card_congr (squarefreeMonicDivisorsEquivPowerset hC),Nat.card_eq_fintype_card]
    simp only [polynomialPrimeFactor,Fintype.card_coe,Finset.card_powerset]
  rw [he]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

omit [Finite F] [Field F] in
/-- A linear cutoff loss is uniformly absorbed by every positive exponential rate. -/
theorem exists_nat_succ_le_const_rpow {q η : ℝ} (hq : 1< q) (hη : 0<η) :
    ∃ A : ℝ, 0< A ∧ ∀ d : ℕ, (d+1 : ℝ)≤ A*q^(η*(d : ℝ)) := by
  have ha : 0< q^η-1 := sub_pos.mpr (Real.one_lt_rpow hq hη)
  refine ⟨1+(q^η-1)⁻¹,by positivity,fun d => ?_⟩
  have hp : (q^η)^d=q^(η*(d : ℝ)) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith : 0≤ q)]
  have hb := one_add_mul_le_pow (a := q^η-1) (by linarith) d
  have hb' : (d : ℝ)*(q^η-1)≤ q^(η*(d : ℝ)) := by
    rw [add_sub_cancel 1 (q^η),hp] at hb
    linarith
  have hd : (d : ℝ)≤ q^(η*(d : ℝ))/(q^η-1) := (le_div_iff₀ ha).mpr hb'
  have h1 : (1 : ℝ)≤ q^(η*(d : ℝ)) := Real.one_le_rpow hq.le (by positivity)
  have hsum := add_le_add hd h1
  exact hsum.trans_eq (by ring)

/-- Uniform Type I estimate; local Weil remains an explicit hypothesis.
The constant precedes both moduli, all degrees, the character and the weights. -/
theorem exists_reciprocalTypeI_bound (η : ℝ) (hη : 0<η) :
    ∃ A : ℝ, 0< A ∧ ∀ (C N : F[X]) [Fintype (AdjoinRoot C)],
      C.Monic → Squarefree C → N.Monic → IsCoprime C N →
      (∀ P : polynomialPrimeFactor C, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X]))) →
      ∀ (ψ : AddChar (AdjoinRoot C) ℂ), ψ.IsPrimitive →
      ∀ (b : AdjoinRoot C), IsUnit b → ∀ (α : F[X] → ℂ), (∀ f, ‖α f‖≤1) →
      ∀ (d K : ℕ), K≤ d →
      ‖∑ k ∈ Finset.range (K+1), reciprocalTypeIRow C N ψ b α d k‖≤
        A*(Nat.card F : ℝ)^(η*((C.natDegree : ℝ)+N.natDegree+d))*
          ((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+
            (Nat.card F : ℝ)^((K : ℝ)+(C.natDegree : ℝ)/2)) := by
  have hq : (1 : ℝ)< Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ)< Nat.card F := zero_lt_one.trans hq
  obtain ⟨A,hA,hdiv⟩ := card_monicDivisors_le_const_rpow (F := F) η hη
  obtain ⟨B,hB,hpoly⟩ := exists_nat_succ_le_const_rpow hq hη
  refine ⟨B*A^2,by positivity,fun C N _ hC hsC hN hCN hWeil ψ hψ b hb α hα d K hK => ?_⟩
  have hTC : (1 : ℝ)≤ Nat.card (monicDivisors C) := by
    let := (finite_monicDivisors hC.ne_zero).fintype
    let : Nonempty (monicDivisors C) := ⟨⟨1,monic_one,one_dvd C⟩⟩
    exact_mod_cast Nat.card_pos (α := monicDivisors C)
  have hW : (2 : ℝ)^Fintype.card (polynomialPrimeFactor C)≤ Nat.card (monicDivisors C) :=
    by exact_mod_cast two_pow_primeFactor_card_le_monicDivisors hC
  have hgather : (Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+
      2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((K : ℝ)+(C.natDegree : ℝ)/2) ≤
      (Nat.card (monicDivisors C) : ℝ)*
        ((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+(Nat.card F : ℝ)^((K : ℝ)+(C.natDegree : ℝ)/2)) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hTC)
      (mul_le_mul_of_nonneg_right hW (by positivity))
  have hloss : (d+1 : ℝ)*(Nat.card (monicDivisors C) : ℝ)*(Nat.card (monicDivisors N) : ℝ) ≤
      (B*A^2)*(Nat.card F : ℝ)^(η*((C.natDegree : ℝ)+N.natDegree+d)) := by
    calc
      _ ≤ (B*(Nat.card F : ℝ)^(η*(d : ℝ)))*
          (A*(Nat.card F : ℝ)^(η*(C.natDegree : ℝ)))*
          (A*(Nat.card F : ℝ)^(η*(N.natDegree : ℝ))) :=
        mul_le_mul (mul_le_mul (hpoly d) (hdiv C hC.ne_zero) (Nat.cast_nonneg _) (by positivity))
          (hdiv N hN.ne_zero) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        calc
          _ = (B*A^2)*((Nat.card F : ℝ)^(η*(d : ℝ))*
              (Nat.card F : ℝ)^(η*(C.natDegree : ℝ))*(Nat.card F : ℝ)^(η*(N.natDegree : ℝ))) := by ring
          _ = _ := by
            rw [←Real.rpow_add hq0,←Real.rpow_add hq0]
            congr 2
            ring
  calc
    _ ≤ (K+1 : ℝ)*(Nat.card (monicDivisors N) : ℝ)*
        ((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+
          2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((K : ℝ)+(C.natDegree : ℝ)/2)) :=
      reciprocalTypeI_norm_le hC hsC hN hCN hWeil hψ hb α hα hK
    _ ≤ (d+1 : ℝ)*(Nat.card (monicDivisors C) : ℝ)*(Nat.card (monicDivisors N) : ℝ)*
        ((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+(Nat.card F : ℝ)^((K : ℝ)+(C.natDegree : ℝ)/2)) := by
      calc
        _ ≤ ((d+1 : ℝ)*(Nat.card (monicDivisors N) : ℝ))*
            ((Nat.card (monicDivisors C) : ℝ)*
              ((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+(Nat.card F : ℝ)^((K : ℝ)+(C.natDegree : ℝ)/2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hK) (Nat.cast_nonneg _))
            hgather (by positivity) (by positivity)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hloss (by positivity)

end
end ChowlaAndTwinPrimeOverFqT
