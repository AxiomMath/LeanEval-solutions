module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ReciprocalSixthMoment

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Fourth moment of weighted additive-character sums

Defines `finiteAdditiveEnergy` and proves the fourth-moment bound for weighted sums of an additive character, `‖∑ α z ψ‖^4 ≲ energy`, via a fourth-moment identity.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped BigOperators ComplexConjugate Classical

noncomputable section

variable {R X Y : Type*} [CommRing R]

/-- Ordered additive energy, including repeated elements and arbitrary index supports. -/
def finiteAdditiveEnergy [Fintype Y] (b : Y → R) : ℕ :=
  (Finset.univ.filter (fun uv : (Fin 2 → Y) × (Fin 2 → Y) =>
    (∑ i, b (uv.1 i))=∑ i, b (uv.2 i))).card

/-- Split the weights from a finite product of bilinear phases. -/
theorem prod_weighted_addChar {I : Type*} [Fintype I]
    (ψ : AddChar R ℂ) (β : Y → ℂ) (b : Y → R) (r : R) (u : I → Y) :
    (∏ i, β (u i)*ψ (r*b (u i))) =
      (∏ i, β (u i))*ψ (r*∑ i, b (u i)) := by
  rw [Finset.prod_mul_distrib,Finset.mul_sum,addChar_finset_sum]

variable [Finite R]

/-- Exact weighted paired-tuple expansion of a bilinear phase. -/
theorem weighted_addChar_pair_product {I : Type*} [Fintype I]
    (ψ : AddChar R ℂ) (β : Y → ℂ) (b : Y → R) (r : R) (u v : I → Y) :
    (∏ i, β (u i)*ψ (r*b (u i))) *
        (∏ i, conj (β (v i)*ψ (r*b (v i)))) =
      ((∏ i, β (u i))*(∏ i, conj (β (v i)))) *
        ψ (r*((∑ i, b (u i))-∑ i, b (v i))) := by
  rw [←map_prod,prod_weighted_addChar,prod_weighted_addChar,map_mul (starRingEnd ℂ),mul_mul_mul_comm]
  rw [←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul,map_prod]
  congr 2
  ring

variable [Fintype R] [Fintype Y]

/-- Primitive orthogonality turns the complete fourth moment into weighted additive energy. -/
theorem weighted_addChar_fourth_moment_identity (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (β : Y → ℂ) (b : Y → R) :
    (↑(∑ r : R, ‖∑ y : Y, β y*ψ (r*b y)‖^4) : ℂ) =
      (Fintype.card R : ℂ) * ∑ uv : (Fin 2 → Y) × (Fin 2 → Y),
        if (∑ i, b (uv.1 i))=∑ i, b (uv.2 i)
        then (∏ i, β (uv.1 i))*(∏ i, conj (β (uv.2 i))) else 0 := by
  rw [show 4=2*2 from rfl,complex_even_moment_expansion]
  simp_rw [weighted_addChar_pair_product,←Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro uv _
  rw [AddChar.sum_mulShift _ hψ]
  by_cases hh : (∑ i, b (uv.1 i))=∑ i, b (uv.2 i)
  · simp only [sub_eq_zero,hh,ite_true,mul_comm]
  · simp only [sub_eq_zero,hh,ite_false,Nat.cast_zero,mul_zero]

omit [Fintype Y] in
/-- Products of weights in a paired tuple have norm at most one. -/
theorem norm_paired_weight_le_one {I : Type*} [Fintype I]
    (β : Y → ℂ) (hβ : ∀ y, ‖β y‖≤1) (u v : I → Y) :
    ‖(∏ i, β (u i))*(∏ i, conj (β (v i)))‖≤1 := by
  rw [norm_mul,norm_prod,norm_prod]
  simp only [Complex.norm_conj]
  have hu : (∏ i, ‖β (u i)‖)≤1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hβ _)
  have hv : (∏ i, ‖β (v i)‖)≤1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hβ _)
  calc
    _ ≤ 1*1 := mul_le_mul hu hv (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
    _ = 1 := one_mul 1

/-- No cancellation estimate is needed to bound the weighted fourth moment by additive energy. -/
theorem weighted_addChar_fourth_moment_le (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (β : Y → ℂ) (hβ : ∀ y, ‖β y‖≤1) (b : Y → R) :
    (∑ r : R, ‖∑ y : Y, β y*ψ (r*b y)‖^4) ≤
      (Fintype.card R : ℝ)*(finiteAdditiveEnergy b : ℝ) := by
  have hs : 0≤∑ r : R, ‖∑ y : Y, β y*ψ (r*b y)‖^4 := by positivity
  have hid := weighted_addChar_fourth_moment_identity ψ hψ β b
  calc
    _ = ‖(Fintype.card R : ℂ) * ∑ uv : (Fin 2 → Y) × (Fin 2 → Y),
        if (∑ i, b (uv.1 i))=∑ i, b (uv.2 i)
        then (∏ i, β (uv.1 i))*(∏ i, conj (β (uv.2 i))) else 0‖ := by
      rw [←hid,Complex.norm_real,Real.norm_of_nonneg hs]
    _ ≤ (Fintype.card R : ℝ)*(finiteAdditiveEnergy b : ℝ) := by
      rw [norm_mul,Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ uv : (Fin 2 → Y) × (Fin 2 → Y),
            ‖if (∑ i, b (uv.1 i))=∑ i, b (uv.2 i)
              then (∏ i, β (uv.1 i))*(∏ i, conj (β (uv.2 i))) else (0 : ℂ)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ uv : (Fin 2 → Y) × (Fin 2 → Y),
            if (∑ i, b (uv.1 i))=∑ i, b (uv.2 i) then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro uv _
          split_ifs
          · exact norm_paired_weight_le_one β hβ uv.1 uv.2
          · simp
        _ = (finiteAdditiveEnergy b : ℝ) := by
          simp [finiteAdditiveEnergy]

variable [Fintype X]

omit [CommRing R] [Finite R] in
/-- Fiber multiplicities control the pullback of any nonnegative function. -/
theorem sum_comp_le_fiber_bound (A : X → R) (f : R → ℝ) (hf : ∀ r, 0≤ f r)
    {L : ℝ} (hL : ∀ r : R, ((Finset.univ.filter (fun x : X => A x=r)).card : ℝ)≤ L) :
    (∑ x : X, f (A x))≤ L*∑ r : R, f r := by
  rw [←Finset.sum_fiberwise' Finset.univ A f,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  simpa only [Finset.sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (hL r) (hf r)

/-- Finite fourth-power Hölder, with an arbitrary unit-bounded outer weight. -/
theorem norm_weighted_sum_pow_four_le (α z : X → ℂ) (hα : ∀ x, ‖α x‖≤1) :
    ‖∑ x : X, α x*z x‖^4≤(Fintype.card X : ℝ)^3*∑ x : X, ‖z x‖^4 := by
  have hn : ‖∑ x : X, α x*z x‖≤∑ x : X, ‖z x‖ := by
    calc
      _ ≤ ∑ x : X, ‖α x*z x‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum (fun x _ => by
        rw [norm_mul]
        simpa using mul_le_mul_of_nonneg_right (hα x) (norm_nonneg (z x)))
  calc
    _ ≤ (∑ x : X, ‖z x‖)^4 := pow_le_pow_left₀ (norm_nonneg _) hn 4
    _ ≤ (Fintype.card X : ℝ)^3*∑ x : X, ‖z x‖^4 :=
      pow_sum_le_card_mul_sum_pow (fun x _ => norm_nonneg (z x)) 3

/-- Weighted bilinear fourth-moment inequality with every residue multiplicity retained. -/
theorem weighted_bilinear_fourth_moment_le (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (A : X → R) (b : Y → R) (α : X → ℂ) (β : Y → ℂ)
    (hα : ∀ x, ‖α x‖≤1) (hβ : ∀ y, ‖β y‖≤1) {L : ℝ} (hL0 : 0≤ L)
    (hL : ∀ r : R, ((Finset.univ.filter (fun x : X => A x=r)).card : ℝ)≤ L) :
    ‖∑ x : X, α x*∑ y : Y, β y*ψ (A x*b y)‖^4 ≤
      (Fintype.card X : ℝ)^3*L*(Fintype.card R : ℝ)*(finiteAdditiveEnergy b : ℝ) := by
  have hh := norm_weighted_sum_pow_four_le α (fun x => ∑ y : Y, β y*ψ (A x*b y)) hα
  have hf := sum_comp_le_fiber_bound A (fun r => ‖∑ y : Y, β y*ψ (r*b y)‖^4)
    (fun _ => by positivity) hL
  have he := weighted_addChar_fourth_moment_le ψ hψ β hβ b
  calc
    _ ≤ (Fintype.card X : ℝ)^3*∑ x : X, ‖∑ y : Y, β y*ψ (A x*b y)‖^4 := hh
    _ ≤ (Fintype.card X : ℝ)^3*(L*∑ r : R, ‖∑ y : Y, β y*ψ (r*b y)‖^4) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ (Fintype.card X : ℝ)^3*(L*((Fintype.card R : ℝ)*(finiteAdditiveEnergy b : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hL0) (by positivity)
    _ = _ := by ring

/-- The fiber hypothesis can equivalently be supplied as a subtype cardinality. -/
theorem weighted_bilinear_fourth_moment_le_subtype (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (A : X → R) (b : Y → R) (α : X → ℂ) (β : Y → ℂ)
    (hα : ∀ x, ‖α x‖≤1) (hβ : ∀ y, ‖β y‖≤1) {L : ℝ} (hL0 : 0≤ L)
    (hL : ∀ r : R, (Nat.card {x : X // A x=r} : ℝ)≤ L) :
    ‖∑ x : X, α x*∑ y : Y, β y*ψ (A x*b y)‖^4 ≤
      (Fintype.card X : ℝ)^3*L*(Fintype.card R : ℝ)*(finiteAdditiveEnergy b : ℝ) := by
  apply weighted_bilinear_fourth_moment_le ψ hψ A b α β hα hβ hL0
  intro r
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hL r

/-- Cardinality and fiber bounds give exactly the expected polynomial-degree prefactor.
This interface retains multiplicity `q^(s-m)` when `s>m`. -/
theorem weighted_bilinear_fourth_moment_le_degree_bound (ψ : AddChar R ℂ)
    (hψ : ψ.IsPrimitive) (A : X → R) (b : Y → R) (α : X → ℂ) (β : Y → ℂ)
    (hα : ∀ x, ‖α x‖≤1) (hβ : ∀ y, ‖β y‖≤1) {q : ℝ} (hq : 0≤ q) (s m : ℕ)
    (hX : (Fintype.card X : ℝ)≤ q^s) (hR : (Fintype.card R : ℝ)≤ q^m)
    (hL : ∀ r : R, ((Finset.univ.filter (fun x : X => A x=r)).card : ℝ)≤ q^(s-m)) :
    ‖∑ x : X, α x*∑ y : Y, β y*ψ (A x*b y)‖^4 ≤
      q^(3*s+max m s)*(finiteAdditiveEnergy b : ℝ) := by
  have hh := weighted_bilinear_fourth_moment_le ψ hψ A b α β hα hβ
    (pow_nonneg hq _) hL
  have hX₃ := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card X)) hX 3
  have hX₃L := mul_le_mul_of_nonneg_right hX₃ (pow_nonneg hq (s-m))
  have hc := mul_le_mul hX₃L hR (Nat.cast_nonneg (Fintype.card R))
    (mul_nonneg (pow_nonneg (pow_nonneg hq s) 3) (pow_nonneg hq (s-m)))
  calc
    _ ≤ (Fintype.card X : ℝ)^3*q^(s-m)*(Fintype.card R : ℝ)*
        (finiteAdditiveEnergy b : ℝ) := hh
    _ ≤ (q^s)^3*q^(s-m)*q^m*(finiteAdditiveEnergy b : ℝ) :=
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = q^(3*s+max m s)*(finiteAdditiveEnergy b : ℝ) := by
      rw [←pow_mul,←pow_add,←pow_add]
      congr 2
      omega

end
end ChowlaAndTwinPrimeOverFqT
