import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalEnergyPairs

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Additive energy of reciprocals in a degree ball

Bounds the additive energy `reciprocalBallEnergy M t` of inverses of units of small degree modulo `M`, both in a raw and in a short-range form.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT
noncomputable section

variable {F : Type*} [Field F] [Finite F]

/-- Aggregate only nonzero reciprocal residues; the zero contribution remains its exact square. -/
theorem reciprocalBallEnergy_le_weighted_sum (M : F[X]) (t : ℕ) {K A B : ℝ}
    (hK : 0≤ K) (hA : 0≤ A) (hB : 0≤ B)
    (hb : ∀ xy : UnitDegreeBall M t × UnitDegreeBall M t, unitBallPairResidue xy≠0 →
      (reciprocalBallPairCount M t (unitBallPairResidue xy) : ℝ) ≤
        K*(A+B*(Nat.card F : ℝ)^(gcd (xy.1.val.val+xy.2.val.val) M).natDegree)) :
    (reciprocalBallEnergy M t : ℝ) ≤ (reciprocalBallPairCount M t 0 : ℝ)^2+
      K*(A*(Nat.card (UnitDegreeBall M t × UnitDegreeBall M t) : ℝ)+
        B*(reciprocalBallGcdWeight M t : ℝ)) := by
  let := Fintype.ofFinite (UnitDegreeBall M t)
  let w (xy : UnitDegreeBall M t × UnitDegreeBall M t) : ℝ :=
    if xy.1.val.val+xy.2.val.val=0 then 0
    else (Nat.card F : ℝ)^(gcd (xy.1.val.val+xy.2.val.val) M).natDegree
  have hw (xy) : 0≤ w xy := by dsimp [w]; split_ifs <;> positivity
  have he : (reciprocalBallEnergy M t : ℝ)=(reciprocalBallPairCount M t 0 : ℝ)^2+
      ∑ xy : UnitDegreeBall M t × UnitDegreeBall M t,
        if unitBallPairResidue xy=0 then (0 : ℝ)
        else (reciprocalBallPairCount M t (unitBallPairResidue xy) : ℝ) := by
    exact_mod_cast reciprocalBallEnergy_eq_zero_sq_add M t
  have hp (xy : UnitDegreeBall M t × UnitDegreeBall M t) :
      (if unitBallPairResidue xy=0 then (0 : ℝ)
        else (reciprocalBallPairCount M t (unitBallPairResidue xy) : ℝ))≤ K*(A+B*w xy) := by
    by_cases h : unitBallPairResidue xy=0
    · rw [ite_eq_left h]
      exact mul_nonneg hK (add_nonneg hA (mul_nonneg hB (hw xy)))
    · rw [ite_eq_right h]
      have hz := unitBallPair_sum_ne_zero_of_residue_ne_zero xy h
      simpa only [w,hz,ite_false] using hb xy h
  have hweight : (∑ xy : UnitDegreeBall M t × UnitDegreeBall M t, w xy)=
      (reciprocalBallGcdWeight M t : ℝ) := by
    unfold reciprocalBallGcdWeight
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro xy _
    dsimp [w]
    split_ifs <;> simp only [Nat.cast_zero,Nat.cast_pow]
  rw [he]
  apply add_le_add_right
  calc
    _ ≤ ∑ xy : UnitDegreeBall M t × UnitDegreeBall M t, K*(A+B*w xy) :=
      Finset.sum_le_sum (fun xy _ => hp xy)
    _ = K*(A*(Nat.card (UnitDegreeBall M t × UnitDegreeBall M t) : ℝ)+
        B*(reciprocalBallGcdWeight M t : ℝ)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,hweight,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
      ring

/-- The unabsorbed energy estimate retains the zero square and one divisor-count factor. -/
theorem exists_reciprocalBallEnergy_raw_bound (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0< C ∧ ∀ M : F[X], M.Monic → Squarefree M → ∀ t : ℕ,
      1≤ t → t≤ M.natDegree →
      (reciprocalBallEnergy M t : ℝ) ≤ (Nat.card F : ℝ)^(2*t)+
        C*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))*
          ((Nat.card F : ℝ)^(2*t)+(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2)+
            (Nat.card (monicDivisors M) : ℝ)*(Nat.card F : ℝ)^(4*(t : ℝ)-M.natDegree)) := by
  obtain ⟨C,hC,hpair⟩ := exists_reciprocalBallPairCount_pointwise_bound (F := F) η hη
  refine ⟨C,hC,fun M hM hsM t ht htc => ?_⟩
  have hq0 : (0 : ℝ)< Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  let K := C*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))
  let A := 1+(Nat.card F : ℝ)^((3*(t : ℝ)-M.natDegree)/2)
  let B := (Nat.card F : ℝ)^(2*(t : ℝ)-M.natDegree)
  have hK : 0≤ K := by dsimp [K]; positivity
  have hA : 0≤ A := by dsimp [A]; positivity
  have hB : 0≤ B := by dsimp [B]; positivity
  have hb := reciprocalBallEnergy_le_weighted_sum M t hK hA hB
    (fun xy _ => hpair M hM hsM t ht htc xy)
  have hz : (reciprocalBallPairCount M t 0 : ℝ)^2≤(Nat.card F : ℝ)^(2*t) := by
    have hh := Nat.pow_le_pow_left (reciprocalBallPairCount_zero_le hM htc) 2
    rw [←pow_mul,mul_comm t 2] at hh
    exact_mod_cast hh
  have hc : (Nat.card (UnitDegreeBall M t × UnitDegreeBall M t) : ℝ)≤(Nat.card F : ℝ)^(2*t) := by
    have hh := Nat.mul_le_mul (card_unitDegreeBall_le M t) (card_unitDegreeBall_le M t)
    rw [←pow_add] at hh
    have he : t+t=2*t := by omega
    rw [he] at hh
    rw [Nat.card_prod]
    exact_mod_cast hh
  have hw : (reciprocalBallGcdWeight M t : ℝ)≤
      (Nat.card (monicDivisors M) : ℝ)*(Nat.card F : ℝ)^(2*t) := by
    exact_mod_cast reciprocalBallGcdWeight_le hM.ne_zero t
  have hpowA : (Nat.card F : ℝ)^((3*(t : ℝ)-M.natDegree)/2)*(Nat.card F : ℝ)^(2*t)=
      (Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hq0]
    congr 1
    push_cast
    ring
  have hpowB : B*(Nat.card F : ℝ)^(2*t)=(Nat.card F : ℝ)^(4*(t : ℝ)-M.natDegree) := by
    dsimp [B]
    rw [←Real.rpow_natCast,←Real.rpow_add hq0]
    congr 1
    push_cast
    ring
  calc
    _ ≤ (reciprocalBallPairCount M t 0 : ℝ)^2+K*
        (A*(Nat.card (UnitDegreeBall M t × UnitDegreeBall M t) : ℝ)+B*(reciprocalBallGcdWeight M t : ℝ)) := hb
    _ ≤ (Nat.card F : ℝ)^(2*t)+K*(A*(Nat.card F : ℝ)^(2*t)+
        B*((Nat.card (monicDivisors M) : ℝ)*(Nat.card F : ℝ)^(2*t))) :=
      add_le_add hz (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hc hA) (mul_le_mul_of_nonneg_left hw hB)) hK)
    _ = _ := by
      dsimp [A,K]
      rw [add_mul,one_mul,hpowA]
      have hterm : B*((Nat.card (monicDivisors M) : ℝ)*(Nat.card F : ℝ)^(2*t))=
          (Nat.card (monicDivisors M) : ℝ)*(Nat.card F : ℝ)^(4*(t : ℝ)-M.natDegree) := by
        calc
          _ = (Nat.card (monicDivisors M) : ℝ)*(B*(Nat.card F : ℝ)^(2*t)) := by ring
          _ = _ := by rw [hpowB]
      exact congrArg (fun x : ℝ => (Nat.card F : ℝ)^(2*t)+
        C*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))*
          ((Nat.card F : ℝ)^(2*t)+(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2)+x)) hterm

/-- Even at radius zero and for the unit modulus, the supported ball has energy at most one. -/
theorem reciprocalBallEnergy_zero_le (M : F[X]) : reciprocalBallEnergy M 0≤1 := by
  let := Fintype.ofFinite (UnitDegreeBall M 0)
  have hc : Nat.card (UnitDegreeBall M 0)≤1 := by
    simpa only [pow_zero] using card_unitDegreeBall_le M 0
  have hf (r : AdjoinRoot M) : Nat.card {f : UnitDegreeBall M 0 // unitBallInverse f=r}≤1 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hc
  have hh := finiteAdditiveEnergy_le_card_cube_mul (unitBallInverse (M := M) (t := 0)) 1 hf
  exact hh.trans (by simpa only [one_pow,mul_one] using Nat.pow_le_pow_left hc 3)

/-- Uniform short-ball reciprocal energy, with the constant chosen before the modulus and radius. -/
theorem exists_reciprocalBallEnergy_short_bound (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0< K ∧ ∀ M : F[X], M.Monic → Squarefree M → ∀ t : ℕ,
      t≤ M.natDegree →
      (reciprocalBallEnergy M t : ℝ) ≤ K*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))*
        ((Nat.card F : ℝ)^(2*t)+(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2)) := by
  have hhalf : 0<η/2 := by positivity
  obtain ⟨C,hC,hraw⟩ := exists_reciprocalBallEnergy_raw_bound (F := F) (η/2) hhalf
  obtain ⟨D,hD,hdiv⟩ := card_monicDivisors_le_const_rpow (F := F) (η/2) hhalf
  let K := 1+C+C*D
  have hK : 1≤ K := by dsimp [K]; have hCD := mul_pos hC hD; linarith only [hC,hCD]
  refine ⟨K,lt_of_lt_of_le zero_lt_one hK,fun M hM hsM t ht => ?_⟩
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hq0 : (0 : ℝ)< Nat.card F := lt_of_lt_of_le zero_lt_one hq
  have hR : 1≤(Nat.card F : ℝ)^((η/2)*(M.natDegree : ℝ)) :=
    Real.one_le_rpow hq (by positivity)
  have hηR : 1≤(Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) :=
    Real.one_le_rpow hq (by positivity)
  by_cases ht0 : t=0
  · subst t
    have he : (reciprocalBallEnergy M 0 : ℝ)≤1 := by exact_mod_cast reciprocalBallEnergy_zero_le M
    apply he.trans
    have hS : 1≤(Nat.card F : ℝ)^(2*0)+(Nat.card F : ℝ)^((7*(0 : ℝ)-M.natDegree)/2) := by
      simp only [mul_zero,pow_zero]
      exact le_add_of_nonneg_right (by positivity)
    simpa only [Nat.cast_zero] using
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hηR) hS
  · have ht1 : 1≤ t := by omega
    let R := (Nat.card F : ℝ)^((η/2)*(M.natDegree : ℝ))
    let S := (Nat.card F : ℝ)^(2*t)+(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2)
    have hS0 : 0≤ S := by dsimp [S]; positivity
    have hR0 : 0≤ R := le_trans zero_le_one hR
    have hRS : R≤ R^2 := by nlinarith only [hR]
    have hR2 : R^2=(Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) := by
      dsimp [R]
      rw [←Real.rpow_natCast,←Real.rpow_mul hq0.le]
      congr 1
      norm_num
      ring
    have hpow : (Nat.card F : ℝ)^(4*(t : ℝ)-M.natDegree)≤
        (Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2) := by
      apply Real.rpow_le_rpow_of_exponent_le hq
      have ht' : (t : ℝ)≤ M.natDegree := by exact_mod_cast ht
      linarith only [ht']
    have hfirst : (Nat.card F : ℝ)^(2*t)≤ S := le_add_of_nonneg_right (by positivity)
    have hsecond : (Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2)≤ S := by
      exact le_add_of_nonneg_left (by positivity)
    have hweighted : (Nat.card (monicDivisors M) : ℝ)*(Nat.card F : ℝ)^(4*(t : ℝ)-M.natDegree)≤ D*R*S := by
      exact mul_le_mul (hdiv M hM.ne_zero) (hpow.trans hsecond) (by positivity)
        (mul_nonneg hD.le hR0)
    have hlin : S+C*R*(S+D*R*S)≤ K*R^2*S := by
      have h1 : S≤ R^2*S := by
        have hh : (1 : ℝ)≤ R^2 := by nlinarith only [hR]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hS0
      have h2 : C*R*S≤ C*R^2*S := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRS hC.le) hS0
      dsimp [K]
      nlinarith only [h1,h2]
    calc
      _ ≤ (Nat.card F : ℝ)^(2*t)+C*R*
          (S+(Nat.card (monicDivisors M) : ℝ)*(Nat.card F : ℝ)^(4*(t : ℝ)-M.natDegree)) :=
        hraw M hM hsM t ht1 ht
      _ ≤ S+C*R*(S+D*R*S) := add_le_add hfirst
        (mul_le_mul_of_nonneg_left (add_le_add_right hweighted S) (mul_nonneg hC.le hR0))
      _ ≤ K*R^2*S := hlin
      _ = _ := by rw [hR2]

end
end ChowlaAndTwinPrimeOverFqT
