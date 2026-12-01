import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalEnergyGcd

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Pair counts for reciprocal energy

Identifies solutions of `1/x + 1/y = a` in the unit ball with pairs of units and expresses the energy as a sum of pair counts `reciprocalBallPairCount`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT
noncomputable section

/-- Clear the two unit denominators in a reciprocal-pair equation. -/
theorem inverse_add_eq_iff_unit_pair {R : Type*} [CommRing R] {x y a : R}
    (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse x+Ring.inverse y=a ↔ a*x*y-x-y=0 := by
  have hs : (Ring.inverse x+Ring.inverse y)*(x*y)=x+y := by
    calc
      _ = (Ring.inverse x*x)*y+(Ring.inverse y*y)*x := by ring
      _ = _ := by rw [Ring.inverse_mul_cancel x hx,Ring.inverse_mul_cancel y hy]; ring
  constructor
  · intro h
    rw [h] at hs
    linear_combination hs
  · intro h
    apply (hx.mul hy).mul_right_cancel
    rw [hs]
    linear_combination -h

variable {F : Type*} [Field F]

/-- The residue of an ordered inverse pair. -/
def unitBallPairResidue {M : F[X]} {t : ℕ} (xy : UnitDegreeBall M t × UnitDegreeBall M t) :
    AdjoinRoot M := unitBallInverse xy.1+unitBallInverse xy.2

/-- The exact pair count in a residue ring. -/
def reciprocalBallPairCount (M : F[X]) (t : ℕ) (a : AdjoinRoot M) : ℕ :=
  Nat.card {xy : UnitDegreeBall M t × UnitDegreeBall M t // unitBallPairResidue xy=a}

/-- The quotient pair equation is exactly the polynomial reciprocal congruence. -/
theorem unitBallPairResidue_eq_iff {M : F[X]} {t : ℕ}
    (xy : UnitDegreeBall M t × UnitDegreeBall M t) (a : F[X]) :
    unitBallPairResidue xy=AdjoinRoot.mk M a ↔ M∣a*xy.1.val.val*xy.2.val.val-xy.1.val.val-xy.2.val.val := by
  rw [←AdjoinRoot.mk_eq_zero]
  simpa only [unitBallPairResidue,unitBallInverse,map_sub,map_mul] using
    (inverse_add_eq_iff_unit_pair (a := AdjoinRoot.mk M a)
      (unitDegreeBall_isUnit_mk xy.1) (unitDegreeBall_isUnit_mk xy.2))

/-- Both support conditions survive the equivalence with the checked pair-count carrier. -/
def reciprocalBallPairEquiv (M a : F[X]) (t : ℕ) :
    {xy : UnitDegreeBall M t × UnitDegreeBall M t // unitBallPairResidue xy=AdjoinRoot.mk M a} ≃
      reciprocalPairSolutions M a t where
  toFun xy := ⟨(xy.val.1.val,xy.val.2.val),xy.val.1.property,xy.val.2.property,
    (unitBallPairResidue_eq_iff xy.val a).mp xy.property⟩
  invFun xy := ⟨(⟨xy.val.1,xy.property.1⟩,⟨xy.val.2,xy.property.2.1⟩),
    (unitBallPairResidue_eq_iff _ a).mpr xy.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pair counts depend only on the residue and equal the polynomial carrier cardinality. -/
theorem reciprocalBallPairCount_eq (M a : F[X]) (t : ℕ) :
    reciprocalBallPairCount M t (AdjoinRoot.mk M a)=Nat.card (reciprocalPairSolutions M a t) :=
  Nat.card_congr (reciprocalBallPairEquiv M a t)

variable [Finite F]

/-- The zero reciprocal residue has only one possible second coordinate per first coordinate. -/
theorem reciprocalBallPairCount_zero_le {M : F[X]} (hM : M.Monic) {t : ℕ}
    (ht : t≤ M.natDegree) : reciprocalBallPairCount M t 0≤ Nat.card F^t := by
  have hh := card_reciprocal_pairs_of_modulus_dvd hM (dvd_zero M) ht
  rw [←reciprocalBallPairCount_eq M 0 t] at hh
  simpa only [map_zero] using hh

/-- The energy is exactly the sum of its reciprocal-pair multiplicities. -/
theorem reciprocalBallEnergy_eq_sum_pairCount (M : F[X]) (t : ℕ) :
    letI := Fintype.ofFinite (UnitDegreeBall M t)
    reciprocalBallEnergy M t=∑ xy : UnitDegreeBall M t × UnitDegreeBall M t,
      reciprocalBallPairCount M t (unitBallPairResidue xy) := by
  let := Fintype.ofFinite (UnitDegreeBall M t)
  exact finiteAdditiveEnergy_eq_sum_pairCount (unitBallInverse (M := M) (t := t))

/-- Isolate the zero-residue square before using any gcd-weighted estimate. -/
theorem reciprocalBallEnergy_eq_zero_sq_add (M : F[X]) (t : ℕ) :
    letI := Fintype.ofFinite (UnitDegreeBall M t)
    reciprocalBallEnergy M t=(reciprocalBallPairCount M t 0)^2+
      ∑ xy : UnitDegreeBall M t × UnitDegreeBall M t,
        if unitBallPairResidue xy=0 then 0 else reciprocalBallPairCount M t (unitBallPairResidue xy) := by
  let := Fintype.ofFinite (UnitDegreeBall M t)
  rw [reciprocalBallEnergy_eq_sum_pairCount]
  have hz : (∑ xy : UnitDegreeBall M t × UnitDegreeBall M t,
      if unitBallPairResidue xy=0 then reciprocalBallPairCount M t 0 else 0) =
      (reciprocalBallPairCount M t 0)^2 := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,reciprocalBallPairCount,
      Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.cast_id,pow_two]
  rw [←hz,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro xy _
  split_ifs with h
  · simp only [h,add_zero]
  · simp

/-- Choose any polynomial representative; the pair estimate is uniform in this choice. -/
def reciprocalResidueRepresentative (M : F[X]) (a : AdjoinRoot M) : F[X] :=
  Classical.choose (AdjoinRoot.mk_surjective a)

omit [Finite F] in
/-- The chosen representative reduces to the original residue class. -/
@[simp] theorem mk_reciprocalResidueRepresentative (M : F[X]) (a : AdjoinRoot M) :
    AdjoinRoot.mk M (reciprocalResidueRepresentative M a)=a :=
  Classical.choose_spec (AdjoinRoot.mk_surjective a)

omit [Finite F] in
/-- A nonzero reciprocal pair has nonzero ordinary polynomial sum in the short range. -/
theorem unitBallPair_sum_ne_zero_of_residue_ne_zero {M : F[X]} {t : ℕ}
    (xy : UnitDegreeBall M t × UnitDegreeBall M t) (hxy : unitBallPairResidue xy≠0) :
    xy.1.val.val+xy.2.val.val≠0 := by
  let a := reciprocalResidueRepresentative M (unitBallPairResidue xy)
  have ha : ¬M∣a := by
    intro h
    apply hxy
    rw [←mk_reciprocalResidueRepresentative M (unitBallPairResidue xy)]
    exact AdjoinRoot.mk_eq_zero.mpr h
  have hc := (unitBallPairResidue_eq_iff xy a).mp
    (mk_reciprocalResidueRepresentative M (unitBallPairResidue xy)).symm
  exact reciprocal_congruence_sum_ne_zero ha xy.1.property xy.2.property hc

/-- The checked pair estimate, with its gcd weight transferred to the ordinary pair sum. -/
theorem exists_reciprocalBallPairCount_pointwise_bound (η : ℝ) (hη : 0<η) :
    ∃ C : ℝ, 0< C ∧ ∀ M : F[X], M.Monic → Squarefree M → ∀ t : ℕ,
      1≤ t → t≤ M.natDegree → ∀ xy : UnitDegreeBall M t × UnitDegreeBall M t,
      (reciprocalBallPairCount M t (unitBallPairResidue xy) : ℝ) ≤
        C*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) *
          (1+(Nat.card F : ℝ)^((3*(t : ℝ)-M.natDegree)/2)+
            (Nat.card F : ℝ)^(2*(t : ℝ)-M.natDegree)*
              (Nat.card F : ℝ)^(gcd (xy.1.val.val+xy.2.val.val) M).natDegree) := by
  obtain ⟨C,hC,hbound⟩ := card_reciprocal_pairs_le_const_rpow (F := F) η hη
  refine ⟨C,hC,fun M hM hsM t ht htc xy => ?_⟩
  let a := reciprocalResidueRepresentative M (unitBallPairResidue xy)
  have hc : M∣a*xy.1.val.val*xy.2.val.val-xy.1.val.val-xy.2.val.val :=
    (unitBallPairResidue_eq_iff xy a).mp
      (mk_reciprocalResidueRepresentative M (unitBallPairResidue xy)).symm
  have hg := reciprocal_congruence_gcd_degree_le hM.ne_zero hc
  have he : reciprocalBallPairCount M t (unitBallPairResidue xy)=
      Nat.card (reciprocalPairSolutions M a t) := by
    rw [←mk_reciprocalResidueRepresentative M (unitBallPairResidue xy),reciprocalBallPairCount_eq]
  rw [he]
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hq0 : (0 : ℝ)< Nat.card F := lt_of_lt_of_le zero_lt_one hq
  have hp : (Nat.card F : ℝ)^(2*(t : ℝ)+(gcd a M).natDegree-M.natDegree) ≤
      (Nat.card F : ℝ)^(2*(t : ℝ)-M.natDegree)*
        (Nat.card F : ℝ)^(gcd (xy.1.val.val+xy.2.val.val) M).natDegree := by
    calc
      _ ≤ (Nat.card F : ℝ)^(2*(t : ℝ)+(gcd (xy.1.val.val+xy.2.val.val) M).natDegree-M.natDegree) :=
        Real.rpow_le_rpow_of_exponent_le hq (by
          have hg' : ((gcd a M).natDegree : ℝ)≤(gcd (xy.1.val.val+xy.2.val.val) M).natDegree := by exact_mod_cast hg
          linarith only [hg'])
      _ = _ := by
        rw [←Real.rpow_natCast,←Real.rpow_add hq0]
        congr 1
        ring
  exact (hbound M a hM hsM t ht htc).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hp _)
      (mul_nonneg hC.le (Real.rpow_nonneg hq0.le _)))

end
end ChowlaAndTwinPrimeOverFqT
