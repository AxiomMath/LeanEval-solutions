import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalEnergy

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Energy of reciprocals of monic polynomials

Compares the energy `reciprocalMonicEnergy` for monic polynomials of degree `t` with that of the full unit ball and derives long- and short-range bounds (`exists_reciprocalMonicEnergy_bound`).
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT
noncomputable section

/-- Injectively restricting the index set can only decrease additive energy. -/
theorem finiteAdditiveEnergy_comp_le {R X Y : Type*} [CommRing R] [Fintype X] [Fintype Y]
    (b : Y → R) (i : X → Y) (hi : Function.Injective i) :
    finiteAdditiveEnergy (b ∘ i)≤ finiteAdditiveEnergy b := by
  rw [finiteAdditiveEnergy_eq_card_pairs,finiteAdditiveEnergy_eq_card_pairs]
  let f : {uv : (X × X) × (X × X) // b (i uv.1.1)+b (i uv.1.2)=b (i uv.2.1)+b (i uv.2.2)} →
      {uv : (Y × Y) × (Y × Y) // b uv.1.1+b uv.1.2=b uv.2.1+b uv.2.2} :=
    fun uv => ⟨((i uv.val.1.1,i uv.val.1.2),(i uv.val.2.1,i uv.val.2.2)),uv.property⟩
  apply Nat.card_le_card_of_injective f
  intro u v huv
  apply Subtype.ext
  exact Prod.ext (Prod.ext (hi (congrArg (fun z => z.val.1.1) huv))
    (hi (congrArg (fun z => z.val.1.2) huv)))
    (Prod.ext (hi (congrArg (fun z => z.val.2.1) huv))
      (hi (congrArg (fun z => z.val.2.2) huv)))

variable {F : Type*} [Field F] [Finite F]

/-- Exact ordered reciprocal energy on the supported monic degree shell. -/
def reciprocalMonicEnergy (M : F[X]) (t : ℕ) : ℕ :=
  letI := Fintype.ofFinite (UnitMonicDegree M t)
  finiteAdditiveEnergy (unitMonicReciprocalPhase (M := M) (s := t) 1)

/-- A monic degree shell injects into the next strict degree ball, preserving unit support. -/
def unitMonicToDegreeBall (M : F[X]) (t : ℕ) : UnitMonicDegree M t → UnitDegreeBall M (t+1) :=
  fun f => ⟨⟨f.val.val,mem_degreeLT.mpr (by
    rw [degree_eq_natDegree f.val.property.1.ne_zero,f.val.property.2]
    exact_mod_cast Nat.lt_succ_self t)⟩,
    ((polynomial_quotient_mk_isUnit_iff_isCoprime M f.val.val).mp f.property).symm⟩

omit [Finite F] in
/-- The map from unit monic polynomials to the degree ball is injective. -/
theorem unitMonicToDegreeBall_injective (M : F[X]) (t : ℕ) :
    Function.Injective (unitMonicToDegreeBall M t) := by
  intro f g h
  exact Subtype.ext (Subtype.ext (congrArg
    (fun z : UnitDegreeBall M (t+1) => z.val.val) h))

/-- The monic-shell energy is bounded by the next degree-ball energy. -/
theorem reciprocalMonicEnergy_le_ball (M : F[X]) (t : ℕ) :
    reciprocalMonicEnergy M t≤ reciprocalBallEnergy M (t+1) := by
  let := Fintype.ofFinite (UnitMonicDegree M t)
  let := Fintype.ofFinite (UnitDegreeBall M (t+1))
  have hh := finiteAdditiveEnergy_comp_le (unitBallInverse (M := M) (t := t+1))
    (unitMonicToDegreeBall M t) (unitMonicToDegreeBall_injective M t)
  have he : unitBallInverse ∘ unitMonicToDegreeBall M t=unitMonicReciprocalPhase 1 := by
    funext f
    simp only [Function.comp_apply,unitBallInverse,unitMonicToDegreeBall,unitMonicReciprocalPhase,one_mul]
  rw [he] at hh
  exact hh

/-- The sharp long-shell energy follows directly from residue multiplicity; no squarefreeness is needed. -/
theorem reciprocalMonicEnergy_le_long {M : F[X]} (hM : M≠0) {t : ℕ}
    (ht : M.natDegree≤ t) : reciprocalMonicEnergy M t≤ Nat.card F^(4*t-M.natDegree) := by
  let := Fintype.ofFinite (UnitMonicDegree M t)
  have hh := finiteAdditiveEnergy_le_card_cube_mul (unitMonicReciprocalPhase (M := M) (s := t) 1)
    (Nat.card F^(t-M.natDegree))
    (card_unitMonicReciprocalPhase_fiber_le hM t 1 isUnit_one)
  calc
    _ ≤ Nat.card (UnitMonicDegree M t)^3*Nat.card F^(t-M.natDegree) := hh
    _ ≤ (Nat.card F^t)^3*Nat.card F^(t-M.natDegree) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_unitMonicDegree_le M t) 3)
    _ = Nat.card F^(4*t-M.natDegree) := by
      rw [←pow_mul,←pow_add]
      congr 1
      omega

/-- Uniform short-shell reciprocal energy, absorbing the fixed loss from the next degree ball. -/
theorem exists_reciprocalMonicEnergy_short_bound (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0< K ∧ ∀ M : F[X], M.Monic → Squarefree M → ∀ t : ℕ,
      t≤ M.natDegree →
      (reciprocalMonicEnergy M t : ℝ) ≤ K*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))*
        ((Nat.card F : ℝ)^(2*t)+(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2)) := by
  obtain ⟨C,hC,hball⟩ := exists_reciprocalBallEnergy_short_bound (F := F) η hη
  let D := max 1 C
  let K := D*(Nat.card F : ℝ)^4
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hq0 : (0 : ℝ)< Nat.card F := lt_of_lt_of_le zero_lt_one hq
  have hD : 1≤ D := le_max_left _ _
  have hCD : C≤ D := le_max_right _ _
  have hK : 1≤ K := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hq)
  refine ⟨K,lt_of_lt_of_le zero_lt_one hK,fun M hM hsM t ht => ?_⟩
  have hR : 1≤(Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) := Real.one_le_rpow hq (by positivity)
  by_cases heq : M.natDegree=t
  · have hlong : reciprocalMonicEnergy M t≤ Nat.card F^(3*t) := by
      have hh := reciprocalMonicEnergy_le_long hM.ne_zero (le_of_eq heq)
      have he : 4*t-M.natDegree=3*t := by omega
      simpa only [he] using hh
    have hp : (Nat.card F : ℝ)^(3*t)=
        (Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2) := by
      rw [←Real.rpow_natCast,heq]
      congr 1
      push_cast
      ring
    have he : (reciprocalMonicEnergy M t : ℝ)≤
        (Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2) := by
      rw [←hp]
      exact_mod_cast hlong
    apply he.trans
    calc
      _ ≤ (Nat.card F : ℝ)^(2*t)+(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2) :=
        le_add_of_nonneg_left (by positivity)
      _ ≤ K*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))*
          ((Nat.card F : ℝ)^(2*t)+(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2)) := by
        exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hK hR)
  · have ht1 : t+1≤ M.natDegree := by omega
    have hfirst : (Nat.card F : ℝ)^(2*(t+1))≤(Nat.card F : ℝ)^4*(Nat.card F : ℝ)^(2*t) := by
      rw [←pow_add]
      exact pow_le_pow_right₀ hq (by omega)
    have hsecond : (Nat.card F : ℝ)^((7*((t+1 : ℕ) : ℝ)-M.natDegree)/2)≤
        (Nat.card F : ℝ)^4*(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2) := by
      rw [←Real.rpow_natCast,←Real.rpow_add hq0]
      apply Real.rpow_le_rpow_of_exponent_le hq
      push_cast
      linarith
    have hCDR : C*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))≤
        D*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ)) :=
      mul_le_mul_of_nonneg_right hCD (by positivity)
    calc
      _ ≤ (reciprocalBallEnergy M (t+1) : ℝ) := by exact_mod_cast reciprocalMonicEnergy_le_ball M t
      _ ≤ C*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))*
          ((Nat.card F : ℝ)^(2*(t+1))+(Nat.card F : ℝ)^((7*((t+1 : ℕ) : ℝ)-M.natDegree)/2)) :=
        hball M hM hsM (t+1) ht1
      _ ≤ D*(Nat.card F : ℝ)^(η*(M.natDegree : ℝ))*
          ((Nat.card F : ℝ)^4*(Nat.card F : ℝ)^(2*t)+
            (Nat.card F : ℝ)^4*(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2)) :=
        mul_le_mul hCDR (add_le_add hfirst hsecond) (by positivity)
          (mul_nonneg (le_trans zero_le_one hD) (by positivity))
      _ = _ := by dsimp [K]; ring

/-- A single uniform interface for all shell degrees, with the usual subexponential degree loss. -/
theorem exists_reciprocalMonicEnergy_bound (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0< K ∧ ∀ M : F[X], M.Monic → Squarefree M → ∀ t : ℕ,
      (reciprocalMonicEnergy M t : ℝ) ≤ K*(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+t))*
        (if t≤ M.natDegree then
          (Nat.card F : ℝ)^(2*t)+(Nat.card F : ℝ)^((7*(t : ℝ)-M.natDegree)/2)
        else (Nat.card F : ℝ)^(4*(t : ℝ)-M.natDegree)) := by
  obtain ⟨C,hC,hshort⟩ := exists_reciprocalMonicEnergy_short_bound (F := F) η hη
  let K := max 1 C
  have hK : 1≤ K := le_max_left _ _
  refine ⟨K,lt_of_lt_of_le zero_lt_one hK,fun M hM hsM t => ?_⟩
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hR : 1≤(Nat.card F : ℝ)^(η*((M.natDegree : ℝ)+t)) := Real.one_le_rpow hq (by positivity)
  by_cases ht : t≤ M.natDegree
  · rw [ite_eq_left ht]
    apply (hshort M hM hsM t ht).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul (le_max_right 1 C) _ (by positivity) (le_trans zero_le_one hK)
    apply Real.rpow_le_rpow_of_exponent_le hq
    have ht0 : (0 : ℝ)≤ t := Nat.cast_nonneg t
    nlinarith only [ht0,hη]
  · rw [ite_eq_right ht]
    have hlong : (reciprocalMonicEnergy M t : ℝ)≤(Nat.card F : ℝ)^(4*t-M.natDegree) := by
      exact_mod_cast reciprocalMonicEnergy_le_long hM.ne_zero (by omega : M.natDegree≤ t)
    have hp : (Nat.card F : ℝ)^(4*t-M.natDegree)=
        (Nat.card F : ℝ)^(4*(t : ℝ)-M.natDegree) := by
      rw [←Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega : M.natDegree≤4*t),Nat.cast_mul,Nat.cast_ofNat]
    rw [hp] at hlong
    exact hlong.trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le hK hR))

end
end ChowlaAndTwinPrimeOverFqT
