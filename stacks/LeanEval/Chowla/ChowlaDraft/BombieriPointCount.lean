module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.BombieriDimensionKernel
public import LeanEval.Chowla.ChowlaDraft.BombieriRRAuxiliary
public import LeanEval.Chowla.ChowlaDraft.BombieriZeroPoleCount
public import LeanEval.Chowla.ChowlaDraft.RationalPlaceVanishing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bombieri's bound on rational places

Final step of Bombieri's argument: the auxiliary function bounds every finite set of rational places over a square-order field, hence the set of rational places is finite and satisfies the square-field upper bound `bombieri_ncard_rational_places_le`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc WithZero BigOperators Classical
open WithZero
noncomputable section
variable (k K : Type*) [Field k] [Finite k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [IsFullConstantField k K]

/-- Bombieri's auxiliary construction bounds every finite set of rational places over a
square finite field once its square root exceeds the elementary genus threshold. -/
theorem bombieri_card_rational_places_le
    (p n : ℕ) [ExpChar k p] [ExpChar K p] [PerfectRing k p]
    (hcard : Nat.card k=p^n*p^n) (hr : (genus k K+2)^2< p^n)
    (T : Finset (PlaceA k K)) (hT : ∀ R∈T, placeDegree k K R=1) :
    T.card≤ Nat.card k+(2*genus k K+1)*(p^n) := by
  classical
  by_cases he : T=∅
  · simp [he]
  obtain ⟨P,hP⟩ := Finset.nonempty_iff_ne_empty.mpr he
  let r := p^n
  let g := genus k K
  let a := r+2*g
  let b := r-1
  have hrpos : 0< r := by dsimp [r]; nlinarith
  have hb : b< p^n := Nat.sub_lt hrpos (by norm_num)
  obtain ⟨f,h,haux⟩ := exists_bombieri_RR_auxiliary_bases k K p n hcard P (hT P hP) a b hb
  have ha : (a : ℤ)=(r : ℤ)+2*genus k K := by simp only [a,g,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hbcast : (b : ℤ)=(r : ℤ)-1 := by
    dsimp [b]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hker := exists_bombieri_matrix_relation
    (ι := Fin (ell k K (Finsupp.single P (a : ℤ))))
    (κ := Fin (ell k K (Finsupp.single P (b : ℤ)))) k K P (hT P hP) r hr
  rw [←ha,←hbcast] at hker
  obtain ⟨c,hc,hrel⟩ := hker f h
  obtain ⟨hne,hmem,hpow,hroot⟩ := haux c hc
  have hvan : ∀ R∈T, R≠P → placeValuation k K R
      (∑ i, (f i : K)^(p^n)*(∑ j, (algebraMap k K (c i j))^(p^n)*(h j : K)))<1 := by
    intro R hR hRP
    apply rational_place_bombieri_auxiliary_root_vanishes k K p n hcard R (hT R hR)
      (fun i => (f i : K)) (fun j => (h j : K)) c ?_ ?_ hrel
    · intro i
      have hm := (f i).property R
      change placeValuation k K R (f i : K)≤ exp ((Finsupp.single P (a : ℤ)) R) at hm
      simpa only [Finsupp.single_eq_of_ne hRP,exp_zero] using hm
    · intro j
      have hm := (h j).property R
      change placeValuation k K R (h j : K)≤ exp ((Finsupp.single P (b : ℤ)) R) at hm
      simpa only [Finsupp.single_eq_of_ne hRP,exp_zero] using hm
  have hmem' : (∑ i, (f i : K)^(p^n*p^n)*(∑ j, c i j • (h j : K)^(p^n)))∈
      RRspace k K (Finsupp.single P (((p^n*p^n : ℕ) : ℤ)*(a : ℤ)+(p^n : ℤ)*(b : ℤ))) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using hmem
  have hcount := bombieri_power_zero_pole_count k K T hT P hP hpow hroot hmem' hvan
  change (r : ℤ)*((T.card : ℤ)-1)≤((r*r : ℕ) : ℤ)*(a : ℤ)+(r : ℤ)*(b : ℤ) at hcount
  rw [ha,hbcast,Nat.cast_mul] at hcount
  rw [hcard]
  apply Int.ofNat_le.mp
  push_cast
  have hrZ : (0 : ℤ)< r := by exact_mod_cast hrpos
  have hz : (T.card : ℤ)≤(r : ℤ)*(r : ℤ)+(2*(genus k K : ℤ)+1)*(r : ℤ) := by
    nlinarith
  exact hz

/-- The uniform finite-subset estimate proves that all rational coordinate places form a finite set. -/
theorem bombieri_finite_rational_places
    (p n : ℕ) [ExpChar k p] [ExpChar K p] [PerfectRing k p]
    (hcard : Nat.card k=p^n*p^n) (hr : (genus k K+2)^2< p^n) :
    {R : PlaceA k K | placeDegree k K R=1}.Finite := by
  by_contra hfin
  obtain ⟨U,hU,hUf,hUc⟩ := Set.Infinite.exists_subset_ncard_eq hfin
    (Nat.card k+(2*genus k K+1)*(p^n)+1)
  have hb := bombieri_card_rational_places_le k K p n hcard hr hUf.toFinset
    (fun R hR => hU (hUf.mem_toFinset.mp hR))
  rw [←Set.ncard_eq_toFinset_card U hUf,hUc] at hb
  omega

/-- The actual set of all rational places satisfies Bombieri's square-field upper bound. -/
theorem bombieri_ncard_rational_places_le
    (p n : ℕ) [ExpChar k p] [ExpChar K p] [PerfectRing k p]
    (hcard : Nat.card k=p^n*p^n) (hr : (genus k K+2)^2< p^n) :
    {R : PlaceA k K | placeDegree k K R=1}.ncard≤
      Nat.card k+(2*genus k K+1)*(p^n) := by
  have hs := bombieri_finite_rational_places k K p n hcard hr
  rw [Set.ncard_eq_toFinset_card _ hs]
  exact bombieri_card_rational_places_le k K p n hcard hr hs.toFinset
    (fun R hR => hs.mem_toFinset.mp hR)

end
end ChowlaAndTwinPrimeOverFqT
