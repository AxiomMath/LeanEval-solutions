import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalEnergyBall
import LeanEval.Chowla.ChowlaDraft.ReciprocalPairCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The gcd weight in reciprocal energy

Relates solutions of `a x y ≡ x + y (mod M)` to gcd conditions, and bounds the number of unit pairs with sum divisible by `D` (`reciprocalBallGcdWeight_le`).
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT
noncomputable section

variable {F : Type*} [Field F]

/-- The congruence alone makes the residue gcd divide the ordinary pair sum. -/
theorem reciprocal_congruence_gcd_dvd_sum {M a x y : F[X]} (h : M∣a*x*y-x-y) :
    gcd a M∣x+y := by
  have h₁ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (gcd_dvd_left a M) x) y
  have h₂ := (gcd_dvd_right a M).trans h
  convert dvd_sub h₁ h₂ using 1
  ring

/-- Only the upper direction of gcd transfer is needed for the energy estimate. -/
theorem reciprocal_congruence_gcd_degree_le {M a x y : F[X]} (hM : M≠0)
    (h : M∣a*x*y-x-y) : (gcd a M).natDegree≤(gcd (x+y) M).natDegree := by
  apply natDegree_le_of_dvd (dvd_gcd (reciprocal_congruence_gcd_dvd_sum h) (gcd_dvd_right a M))
  exact gcd_ne_zero_of_right hM

/-- A nonzero reciprocal residue cannot come from an ordinary zero sum. -/
theorem reciprocal_congruence_sum_ne_zero {M a x y : F[X]} (ha : ¬M∣a)
    (hx : IsCoprime x M) (hy : IsCoprime y M) (h : M∣a*x*y-x-y) : x+y≠0 := by
  intro hz
  have haxy : M∣a*(x*y) := by
    convert h using 1
    linear_combination hz
  exact ha ((hx.mul_left hy).symm.dvd_of_dvd_mul_right haxy)

variable [Finite F]

/-- A divisibility condition on a pair sum has the expected degree-ball count. -/
theorem card_unitDegreeBall_sum_dvd_le (M D : F[X]) (hD : D≠0) (t : ℕ) :
    Nat.card {xy : UnitDegreeBall M t × UnitDegreeBall M t //
      D∣xy.1.val.val+xy.2.val.val}≤ Nat.card F^t*Nat.card F^(t-D.natDegree) := by
  let S := {xy : UnitDegreeBall M t × UnitDegreeBall M t // D∣xy.1.val.val+xy.2.val.val}
  have hf (x : UnitDegreeBall M t) :
      Nat.card {xy : S // xy.val.1=x}≤ Nat.card F^(t-D.natDegree) := by
    let T := {y : F[X] // (y-0).degree<(t : WithBot ℕ) ∧ D∣y-(-x.val.val)}
    let : Finite T := finite_degreeBall_subtype t 0 (fun y => D∣y-(-x.val.val))
    let f : {xy : S // xy.val.1=x} → T := fun xy =>
      ⟨xy.val.val.2.val.val,by simpa using mem_degreeLT.mp xy.val.val.2.val.property,by
        have hh := xy.val.property
        rw [xy.property] at hh
        simpa only [sub_neg_eq_add,add_comm] using hh⟩
    have hi : Function.Injective f := by
      intro u v huv
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext (u.property.trans v.property.symm)
      exact Subtype.ext (Subtype.ext (congrArg (fun z : T => z.val) huv))
    exact (Nat.card_le_card_of_injective f hi).trans
      (card_progression_ball_le t (-x.val.val) 0 D hD)
  exact (card_le_card_mul_of_fiber_le (fun xy : S => xy.val.1) _ hf).trans
    (Nat.mul_le_mul_right _ (card_unitDegreeBall_le M t))

/-- The gcd weight is summed only over pairs with nonzero ordinary sum. -/
def reciprocalBallGcdWeight (M : F[X]) (t : ℕ) : ℕ :=
  letI := Fintype.ofFinite (UnitDegreeBall M t)
  ∑ xy : UnitDegreeBall M t × UnitDegreeBall M t,
    if xy.1.val.val+xy.2.val.val=0 then 0
    else Nat.card F^(gcd (xy.1.val.val+xy.2.val.val) M).natDegree

/-- Summing gcd weights costs one divisor count, with no extra radius factor. -/
theorem reciprocalBallGcdWeight_le {M : F[X]} (hM : M≠0) (t : ℕ) :
    reciprocalBallGcdWeight M t≤ Nat.card (monicDivisors M)*Nat.card F^(2*t) := by
  let := Fintype.ofFinite (UnitDegreeBall M t)
  let := (finite_monicDivisors hM).fintype
  have hp (xy : UnitDegreeBall M t × UnitDegreeBall M t) :
      (if xy.1.val.val+xy.2.val.val=0 then 0
        else Nat.card F^(gcd (xy.1.val.val+xy.2.val.val) M).natDegree) ≤
      ∑ D : monicDivisors M,
        if D.val∣xy.1.val.val+xy.2.val.val ∧ D.val.natDegree< t then Nat.card F^D.val.natDegree else 0 := by
    by_cases hz : xy.1.val.val+xy.2.val.val=0
    · simp only [hz,ite_true]
      exact Nat.zero_le _
    · rw [ite_eq_right hz]
      have hmon : (gcd (xy.1.val.val+xy.2.val.val) M).Monic := by
        rw [gcd_comm]
        exact monic_gcd_of_left_ne_zero hM
      let D : monicDivisors M := ⟨gcd (xy.1.val.val+xy.2.val.val) M,hmon,gcd_dvd_right _ _⟩
      have hdeg : D.val.natDegree< t := by
        have hs : (xy.1.val.val+xy.2.val.val).degree<(t : WithBot ℕ) :=
          (degree_add_le _ _).trans_lt (max_lt
            (mem_degreeLT.mp xy.1.val.property) (mem_degreeLT.mp xy.2.val.property))
        exact (natDegree_le_of_dvd (gcd_dvd_left _ _) hz).trans_lt
          ((natDegree_lt_iff_degree_lt hz).mpr hs)
      have hterm := Finset.single_le_sum (fun D (_ : D ∈ Finset.univ) =>
        Nat.zero_le (if D.val∣xy.1.val.val+xy.2.val.val ∧ D.val.natDegree< t
          then Nat.card F^D.val.natDegree else 0)) (Finset.mem_univ D)
      have hdiv : D.val∣xy.1.val.val+xy.2.val.val := gcd_dvd_left _ _
      simpa only [hdiv,hdeg,and_self,ite_true] using hterm
  have hD (D : monicDivisors M) :
      (∑ xy : UnitDegreeBall M t × UnitDegreeBall M t,
        if D.val∣xy.1.val.val+xy.2.val.val ∧ D.val.natDegree< t then Nat.card F^D.val.natDegree else 0) ≤
      Nat.card F^(2*t) := by
    by_cases hd : D.val.natDegree< t
    · simp only [hd,and_true]
      calc
        _ = Nat.card {xy : UnitDegreeBall M t × UnitDegreeBall M t //
            D.val∣xy.1.val.val+xy.2.val.val}*Nat.card F^D.val.natDegree := by
          rw [←Finset.sum_filter]
          simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.cast_id]
        _ ≤ (Nat.card F^t*Nat.card F^(t-D.val.natDegree))*Nat.card F^D.val.natDegree :=
          Nat.mul_le_mul_right _ (card_unitDegreeBall_sum_dvd_le M D.val D.property.1.ne_zero t)
        _ = Nat.card F^(2*t) := by
          rw [←pow_add,←pow_add]
          congr 1
          omega
    · simp [hd]
  calc
    _ ≤ ∑ xy : UnitDegreeBall M t × UnitDegreeBall M t, ∑ D : monicDivisors M,
        if D.val∣xy.1.val.val+xy.2.val.val ∧ D.val.natDegree< t then Nat.card F^D.val.natDegree else 0 :=
      Finset.sum_le_sum (fun xy _ => hp xy)
    _ = ∑ D : monicDivisors M, ∑ xy : UnitDegreeBall M t × UnitDegreeBall M t,
        if D.val∣xy.1.val.val+xy.2.val.val ∧ D.val.natDegree< t then Nat.card F^D.val.natDegree else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _D : monicDivisors M, Nat.card F^(2*t) := Finset.sum_le_sum (fun D _ => hD D)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]

end
end ChowlaAndTwinPrimeOverFqT
