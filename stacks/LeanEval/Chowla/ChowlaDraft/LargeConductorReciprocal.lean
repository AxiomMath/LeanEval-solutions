import Mathlib
import LeanEval.Chowla.ChowlaDraft.CorrectedReciprocalAssembly
import LeanEval.Chowla.ChowlaDraft.ReciprocalTypeII
import LeanEval.Chowla.ChowlaDraft.VaughanReciprocal

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Reciprocal bound for large conductors

Defines the hypothesis `PolynomialKloostermanWeil` (a Weil-type bound for polynomial Kloosterman sums) and derives from it, together with the Riemann hypothesis, the corrected reciprocal bound for large conductors (`large_conductor_reciprocal_bound`).
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]

local instance largeReciprocalPrimeFact {C : F[X]} (P : polynomialPrimeFactor C) :
    Fact (Irreducible (P : F[X])) := ⟨polynomialPrimeFactor_irreducible C P⟩
local instance largeReciprocalPrimeFinite {C : F[X]} (P : polynomialPrimeFactor C) :
    Finite (AdjoinRoot (P : F[X])) :=
  finite_quotient_span_polynomial (polynomialPrimeFactor_irreducible C P).ne_zero
local instance largeReciprocalPrimeFintype {C : F[X]} (P : polynomialPrimeFactor C) :
    Fintype (AdjoinRoot (P : F[X])) := Fintype.ofFinite _

/-- The local Weil hypothesis is uniform in the irreducible polynomial and finite field quotient. -/
def PolynomialKloostermanWeil (F : Type*) [Field F] [Finite F] : Prop :=
  ∀ P : F[X], P.Monic → ∀ hP : Irreducible P,
    letI : Fact (Irreducible P) := ⟨hP⟩
    letI : Finite (AdjoinRoot P) := finite_quotient_span_polynomial hP.ne_zero
    letI : Fintype (AdjoinRoot P) := Fintype.ofFinite _
    FiniteFieldKloostermanWeilBound (AdjoinRoot P)

/-- Uniform irreducible-polynomial Weil specializes to every conductor prime factor. -/
theorem PolynomialKloostermanWeil.primeFactor (h : PolynomialKloostermanWeil F)
    {C : F[X]} (hC : C.Monic) (P : polynomialPrimeFactor C) :
    FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])) :=
  h P (polynomialPrimeFactor_monic hC.ne_zero P) (polynomialPrimeFactor_irreducible C P)

/-- Vaughan, local Kloosterman Weil, and unconditional reciprocal energy prove the
large-conductor bound with all constants chosen before moduli and characters. -/
theorem large_conductor_reciprocal_bound (hWeil : PolynomialKloostermanWeil F) :
    LargeConductorReciprocalBound F := by
  intro θ hθ
  let η : ℝ := 13*θ/81
  have hη : 0<η := by dsimp [η]; positivity
  have hq : (1 : ℝ)< Nat.card F := by
    let := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.one_lt_card (α := F)
  have hq0 : (0 : ℝ)< Nat.card F := zero_lt_one.trans hq
  obtain ⟨A,hA,hweights⟩ := exists_bounded_vaughan_weights (F := F) η hη
  obtain ⟨I,hI,hTypeI⟩ := exists_reciprocalTypeI_bound (F := F) η hη
  obtain ⟨J,hJ,hTypeII⟩ := exists_reciprocalTypeII_symmetric_bound (F := F) η hη
  obtain ⟨B,hB,hcount⟩ := exists_nat_succ_le_const_rpow hq hη
  refine ⟨A*(2*I+B*J),by positivity,fun C N hC hN hsC _hsN hCN d hlo hhi hdc ψ hψ => ?_⟩
  let m := (C*N).natDegree
  let U := ⌊(m : ℝ)/4-(d : ℝ)/8⌋₊
  have hm : (C.natDegree : ℝ)+N.natDegree=(m : ℝ) := by
    dsimp [m]
    rw [natDegree_mul hC.ne_zero hN.ne_zero,Nat.cast_add]
  have hcm : C.natDegree≤ m := by
    dsimp [m]
    rw [natDegree_mul hC.ne_zero hN.ne_zero]
    omega
  have hhiR : 13*(d : ℝ)≤14*(m : ℝ) := by exact_mod_cast hhi
  obtain ⟨hUd,hcut⟩ := reciprocal_extended_floor_cutoff hlo hhiR
  change 2*U< d at hUd
  have hcut' : ∀ t : ℕ, U< t → (m : ℝ)/4-(d : ℝ)/8< t := hcut
  let α := normalizedVaughanShort A η U d (F := F)
  let β := normalizedVaughanLong A η U d (F := F)
  let μ : F[X] → ℂ := fun f => (moebius f : ℂ)
  let Q := (Nat.card F : ℝ)^(η*(d : ℝ))
  let R := (Nat.card F : ℝ)^(η*((m : ℝ)+d))
  let P := (Nat.card F : ℝ)^(3*(m : ℝ)/16+25*(d : ℝ)/32)
  let SI := ∑ k ∈ Finset.range (2*U+1), reciprocalTypeIRow C N ψ 1 α d k
  let SII := ∑ k ∈ (Finset.range (d+1)).filter (fun k => U< k ∧ U< d-k),
    reciprocalTypeII C N ψ 1 μ β k (d-k)
  have hα : ∀ f, ‖α f‖≤1 := fun f => ((hweights U d).1 f).1
  have hβ : ∀ f, ‖β f‖≤1 := fun f => ((hweights U d).1 f).2
  have hμ : ∀ f, ‖μ f‖≤1 := by
    intro f
    dsimp [μ]
    unfold moebius
    split_ifs <;> simp
  have hQ : 0≤ Q := by dsimp [Q]; positivity
  have hR : 0≤ R := by dsimp [R]; positivity
  have hP : 0≤ P := by dsimp [P]; positivity
  have hQR : Q≤ R := by
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    exact mul_le_mul_of_nonneg_left (by have hh : (0 : ℝ)≤ m := Nat.cast_nonneg _; linarith) hη.le
  have hR1 : 1≤ R := Real.one_le_rpow hq.le (by positivity)
  have hSI : ‖SI‖≤(2*I)*R*P := by
    let : Finite (AdjoinRoot C) := finite_quotient_span_polynomial hC.ne_zero
    let : Fintype (AdjoinRoot C) := Fintype.ofFinite _
    have hb := hTypeI C N hC hsC hN hCN (hWeil.primeFactor hC) ψ hψ 1 isUnit_one α hα d (2*U) hUd.le
    have hex := reciprocal_extended_typeI hlo hhiR (by exact_mod_cast hcm) hdc
    have hu0 := (reciprocal_extended_cutoff hlo hhiR).1
    have huf : (U : ℝ)≤(m : ℝ)/4-(d : ℝ)/8 := Nat.floor_le hu0.le
    have he₁ : (Nat.card F : ℝ)^((d : ℝ)-C.natDegree)≤ P :=
      Real.rpow_le_rpow_of_exponent_le hq.le hex.1
    have he₂ : (Nat.card F : ℝ)^((2*U : ℕ)+(C.natDegree : ℝ)/2)≤ P := by
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      have hh := hex.2
      push_cast
      linarith only [huf,hh]
    have hdeg : η*((C.natDegree : ℝ)+N.natDegree+d)=η*((m : ℝ)+d) := by rw [hm]
    rw [hdeg] at hb
    change ‖SI‖≤ I*R*((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+
      (Nat.card F : ℝ)^((2*U : ℕ)+(C.natDegree : ℝ)/2)) at hb
    calc
      _ ≤ I*R*((Nat.card F : ℝ)^((d : ℝ)-C.natDegree)+
          (Nat.card F : ℝ)^((2*U : ℕ)+(C.natDegree : ℝ)/2)) := hb
      _ ≤ I*R*(P+P) := mul_le_mul_of_nonneg_left (add_le_add he₁ he₂) (by positivity)
      _ = _ := by ring
  have hSII : ‖SII‖≤ B*J*Q*R*P := by
    have hrow (k : ℕ) (hk : k∈(Finset.range (d+1)).filter (fun k => U< k ∧ U< d-k)) :
        ‖reciprocalTypeII C N ψ 1 μ β k (d-k)‖≤ J*R*P := by
      obtain ⟨hk,hkU,hdkU⟩ := Finset.mem_filter.mp hk
      have hkd : k≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact hTypeII C N hC hsC ψ hψ 1 isUnit_one μ β hμ hβ k (d-k) d m hcm hdc hhiR
        (Nat.add_sub_of_le hkd) (hcut' _ hkU) (hcut' _ hdkU)
    calc
      _ ≤ ∑ _k ∈ (Finset.range (d+1)).filter (fun k => U< k ∧ U< d-k), J*R*P := by
        apply (norm_sum_le _ _).trans
        exact Finset.sum_le_sum hrow
      _ ≤ ∑ _k ∈ Finset.range (d+1), J*R*P :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
      _ = (d+1 : ℝ)*(J*R*P) := by simp [mul_assoc]
      _ ≤ (B*Q)*(J*R*P) := mul_le_mul_of_nonneg_right (hcount d) (by positivity)
      _ = _ := by ring
  have heq := reciprocal_mobius_vaughan_normalized C N ψ U d hUd ((A*Q : ℝ) : ℂ) α β
    (fun f hf hfd => ((hweights U d).2 f hf hfd).1)
    (fun f hf hfd => ((hweights U d).2 f hf hfd).2)
  change (∑' f : {f : MonicDegree F d // IsCoprime f.val (C*N)},
    (moebius f.val.val : ℂ)*ψ (Ring.inverse (AdjoinRoot.mk C f.val.val))) =
      ((A*Q : ℝ) : ℂ)*(-SI+SII) at heq
  rw [heq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hA.le hQ)]
  have hinner : ‖-SI+SII‖≤(2*I+B*J)*R^2*P := by
    calc
      _ ≤ ‖SI‖+‖SII‖ := by simpa only [norm_neg] using norm_add_le (-SI) SII
      _ ≤ (2*I)*R*P+B*J*Q*R*P := add_le_add hSI hSII
      _ ≤ (2*I)*R^2*P+B*J*R*R*P := by
        apply add_le_add
        · have hh : R≤ R^2 := by nlinarith only [hR,hR1]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) hP
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQR (by positivity)) hR) hP
      _ = _ := by ring
  have hloss : R^3*P≤(Nat.card F : ℝ)^((3/16+θ)*(m : ℝ)+25*(d : ℝ)/32) := by
    have hpow : R^3=(Nat.card F : ℝ)^((13*θ/27)*((m : ℝ)+d)) := by
      dsimp [R,η]
      rw [←Real.rpow_natCast,←Real.rpow_mul hq0.le]
      congr 1
      ring
    rw [hpow]
    exact reciprocal_extended_rpow_loss hq.le hθ.le hhiR le_rfl
  calc
    _ ≤ (A*Q)*((2*I+B*J)*R^2*P) := mul_le_mul_of_nonneg_left hinner (mul_nonneg hA.le hQ)
    _ ≤ (A*R)*((2*I+B*J)*R^2*P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQR hA.le) (by positivity)
    _ = (A*(2*I+B*J))*(R^3*P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hloss (by positivity)

/-- The full corrected reciprocal estimate now has only the explicit local Weil
and nonprincipal Dirichlet-L RH inputs. -/
theorem corrected_reciprocal_bound_of_weil_and_RH (hWeil : PolynomialKloostermanWeil F)
    (hRH : PolynomialDirichletMobiusRH F) (hq : 128≤(Nat.card F : ℝ)) :
    CorrectedReciprocalMobiusBound F :=
  corrected_reciprocal_bound_of_large_conductor hRH (large_conductor_reciprocal_bound hWeil) hq

end
end ChowlaAndTwinPrimeOverFqT
