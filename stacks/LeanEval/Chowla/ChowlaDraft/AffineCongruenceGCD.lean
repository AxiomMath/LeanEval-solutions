import Mathlib
import LeanEval.Chowla.ChowlaDraft.PrimeProgressionDivisorSplit
import LeanEval.Chowla.ChowlaDraft.PrimitiveAffineFamily

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# gcd reduction of affine congruences

Solvability of `C*f ≡ h (mod B)` over `F[X]` forces `gcd(C,B) ∣ h`; cancelling the gcd reduces to a coprime congruence, whose solutions form a single residue class with a unique representative below the modulus.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators ChowlaAndTwinPrimeOverFqT
variable {F : Type*} [Field F]

/-- Solvability forces the common factor of coefficient and modulus to divide the shift. -/
theorem affine_congruence_gcd_dvd {C B h f : F[X]} (hf : B ∣ C*f-h) : gcd C B ∣ h := by
  have hCf : gcd C B ∣ C*f := dvd_mul_of_dvd_left (gcd_dvd_left C B) f
  have hdiff := (gcd_dvd_right C B).trans hf
  convert dvd_sub hCf hdiff using 1
  ring

/-- An incompatible common factor excludes every solution, regardless of its degree. -/
theorem affine_congruence_no_solution {C B h : F[X]} (hh : ¬gcd C B ∣ h) :
    ∀ f : F[X], ¬B ∣ C*f-h := fun _ hf => hh (affine_congruence_gcd_dvd hf)

/-- Cancelling the gcd reduces the compatible congruence to a coprime one. -/
theorem affine_congruence_div_gcd_iff {C B h : F[X]} (hC : C.Monic) (hB : B.Monic)
    (hh : gcd C B ∣ h) (f : F[X]) :
    B ∣ C*f-h ↔ B / gcd C B ∣ (C / gcd C B)*f-h / gcd C B := by
  obtain ⟨hD, _, _, _, hCD, hBD, _, _⟩ := monic_primitive_affine_gcd_properties hC hB
  have hhD := EuclideanDomain.mul_div_cancel' hD.ne_zero hh
  have he : C*f-h = gcd C B*((C / gcd C B)*f-h / gcd C B) := by
    calc
      _ = (gcd C B*(C / gcd C B))*f-gcd C B*(h / gcd C B) := by rw [← hCD, hhD]
      _ = _ := by ring
  rw [he]
  conv_lhs => lhs; rw [hBD]
  exact mul_dvd_mul_iff_left hD.ne_zero

/-- Coprime linear congruences have a unique representative below the modulus,
including the zero representative when the modulus is one. -/
theorem exists_unique_coprime_congruence_remainder {C B : F[X]} (hB : B.Monic)
    (hcop : IsCoprime C B) (h : F[X]) :
    ∃ L : F[X], L.degree < B.degree ∧ B ∣ C*L-h ∧
      (∀ f : F[X], B ∣ C*f-h ↔ f %ₘ B = L) ∧
      (∀ L' : F[X], L'.degree < B.degree → B ∣ C*L'-h → L'=L) := by
  obtain ⟨b, hb⟩ := exists_inverse_progression_residue hcop h
  let L := b %ₘ B
  have hiff (f : F[X]) : B ∣ C*f-h ↔ f %ₘ B = L := by
    rw [hb f, ← modByMonic_eq_zero_iff_dvd hB, sub_modByMonic, sub_eq_zero]
  have hLdeg : L.degree < B.degree := degree_modByMonic_lt _ hB
  have hLmod : L %ₘ B = L := (modByMonic_eq_self_iff hB).mpr hLdeg
  refine ⟨L,hLdeg,(hiff L).mpr hLmod,hiff,?_⟩
  intro L' hL'deg hL'
  exact ((modByMonic_eq_self_iff hB).mpr hL'deg).symm.trans ((hiff L').mp hL')

/-- A compatible noncoprime congruence is exactly one residue class modulo `B/gcd(C,B)`. -/
theorem exists_affine_congruence_gcd_remainder {C B h : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hh : gcd C B ∣ h) :
    ∃ L : F[X], L.degree < (B / gcd C B).degree ∧ B ∣ C*L-h ∧
      (∀ f : F[X], B ∣ C*f-h ↔ f %ₘ (B / gcd C B) = L) ∧
      (∀ L' : F[X], L'.degree < (B / gcd C B).degree → B ∣ C*L'-h → L'=L) := by
  obtain ⟨_, _, hB₀, hcop, _, _, _, _⟩ := monic_primitive_affine_gcd_properties hC hB
  obtain ⟨L,hLdeg,hL,hiff,hunique⟩ :=
    exists_unique_coprime_congruence_remainder hB₀ hcop.symm (h / gcd C B)
  refine ⟨L,hLdeg,(affine_congruence_div_gcd_iff hC hB hh L).mpr hL,?_,?_⟩
  · intro f
    exact (affine_congruence_div_gcd_iff hC hB hh f).trans (hiff f)
  · intro L' hL'deg hL'
    exact hunique L' hL'deg ((affine_congruence_div_gcd_iff hC hB hh L').mp hL')

/-- Any exact residue characterization turns the monic solutions into a monic quotient stratum. -/
noncomputable def monicAffineCongruenceEquiv {C B h P L : F[X]} (hP : P.Monic)
    (hL : L.degree < P.degree) (hcong : ∀ f : F[X], B ∣ C*f-h ↔ f %ₘ P = L)
    {n : ℕ} (hn : P.natDegree ≤ n) :
    {f : F[X] // f.Monic ∧ f.natDegree=n ∧ B ∣ C*f-h} ≃
      {g : F[X] // g.Monic ∧ g.natDegree=n-P.natDegree} :=
  (Equiv.subtypeEquivRight (fun f =>
    and_congr_right (fun _ => and_congr_right (fun _ => hcong f)))).trans
    (monicResidueEquiv hP hn L hL)

/-- Evaluation formula for the inverse of the monic affine congruence equivalence. -/
@[simp]
theorem monicAffineCongruenceEquiv_symm_apply {C B h P L : F[X]} (hP : P.Monic)
    (hL : L.degree < P.degree) (hcong : ∀ f : F[X], B ∣ C*f-h ↔ f %ₘ P = L)
    {n : ℕ} (hn : P.natDegree ≤ n)
    (g : {g : F[X] // g.Monic ∧ g.natDegree=n-P.natDegree}) :
    ((monicAffineCongruenceEquiv hP hL hcong hn).symm g : F[X]) = L+P*g.val := rfl

/-- The exact quotient becomes an affine form with coefficient `C/gcd(C,B)`.
The offset `(C*L-h)/B` is not required to be monic. -/
theorem affine_congruence_quotient_identity {C B h L : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hL : B ∣ C*L-h) (g : F[X]) :
    (C*(L+(B / gcd C B)*g)-h) / B =
      (C*L-h) / B + (C / gcd C B)*g := by
  obtain ⟨_, _, _, _, hCD, hBD, _, _⟩ := monic_primitive_affine_gcd_properties hC hB
  have hBA := EuclideanDomain.mul_div_cancel' hB.ne_zero hL
  have hCB : C*(B / gcd C B) = B*(C / gcd C B) := by
    calc
      _ = (gcd C B*(C / gcd C B))*(B / gcd C B) := by rw [← hCD]
      _ = (gcd C B*(B / gcd C B))*(C / gcd C B) := by ring
      _ = _ := by rw [← hBD]
  have he : C*(L+(B / gcd C B)*g)-h = B*((C*L-h) / B+(C / gcd C B)*g) := by
    calc
      _ = (C*L-h)+(C*(B / gcd C B))*g := by ring
      _ = B*((C*L-h) / B)+(B*(C / gcd C B))*g := by rw [hCB,hBA]
      _ = _ := by ring
  rw [← divByMonic_eq_div _ hB, he, mul_divByMonic_cancel_left _ hB]

/-- The two affine forms have cross-difference exactly the negative reduced shift. -/
theorem affine_congruence_cross_difference {C B h L : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hL : B ∣ C*L-h) :
    ((C*L-h) / B)*(B / gcd C B)-L*(C / gcd C B) = -(h / gcd C B) := by
  obtain ⟨hD, _, _, _, hCD, hBD, _, _⟩ := monic_primitive_affine_gcd_properties hC hB
  have hh := affine_congruence_gcd_dvd hL
  have hhD := EuclideanDomain.mul_div_cancel' hD.ne_zero hh
  have hBA := EuclideanDomain.mul_div_cancel' hB.ne_zero hL
  apply mul_left_cancel₀ hD.ne_zero
  calc
    _ = (gcd C B*(B / gcd C B))*((C*L-h) / B)-
        (gcd C B*(C / gcd C B))*L := by ring
    _ = B*((C*L-h) / B)-C*L := by rw [← hBD, ← hCD]
    _ = -h := by rw [hBA]; ring
    _ = -(gcd C B*(h / gcd C B)) := congrArg Neg.neg hhD.symm
    _ = _ := by ring

/-- A nonzero shift makes the rational cross-difference nonzero. -/
theorem affine_congruence_cross_difference_ne_zero {C B h L : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hh : h ≠ 0) (hL : B ∣ C*L-h) :
    ((C*L-h) / B)*(B / gcd C B)-L*(C / gcd C B) ≠ 0 := by
  rw [affine_congruence_cross_difference hC hB hL, neg_ne_zero]
  intro he
  have hD : gcd C B ≠ 0 := (monic_gcd_of_left_ne_zero hC.ne_zero).ne_zero
  have hm := EuclideanDomain.mul_div_cancel' hD (affine_congruence_gcd_dvd hL)
  rw [he,mul_zero] at hm
  exact hh hm.symm

/-- Both new affine common factors divide the reduced fixed shift. -/
theorem affine_congruence_common_factors_dvd {C B h L : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hL : B ∣ C*L-h) :
    gcd L (B / gcd C B) ∣ h / gcd C B ∧
      gcd ((C*L-h) / B) (C / gcd C B) ∣ h / gcd C B := by
  have he := affine_congruence_cross_difference hC hB hL
  constructor
  · apply dvd_neg.mp
    rw [← he]
    exact dvd_sub
      (dvd_mul_of_dvd_right (gcd_dvd_right L (B / gcd C B)) _)
      (dvd_mul_of_dvd_left (gcd_dvd_left L (B / gcd C B)) _)
  · apply dvd_neg.mp
    rw [← he]
    exact dvd_sub
      (dvd_mul_of_dvd_left (gcd_dvd_left ((C*L-h) / B) (C / gcd C B)) _)
      (dvd_mul_of_dvd_right (gcd_dvd_right ((C*L-h) / B) (C / gcd C B)) _)

/-- The two new common factors are coprime, so their product divides the reduced shift. -/
theorem affine_congruence_common_factor_product_dvd {C B h L : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hL : B ∣ C*L-h) :
    gcd L (B / gcd C B) * gcd ((C*L-h) / B) (C / gcd C B) ∣ h / gcd C B := by
  obtain ⟨_, _, _, hcop, _, _, _, _⟩ := monic_primitive_affine_gcd_properties hC hB
  have hx := hcop.of_isCoprime_of_dvd_left (gcd_dvd_right L (B / gcd C B))
  have hcop' := hx.of_isCoprime_of_dvd_right (gcd_dvd_right ((C*L-h) / B) (C / gcd C B))
  obtain ⟨h1,h2⟩ := affine_congruence_common_factors_dvd hC hB hL
  exact hcop'.mul_dvd h1 h2

/-- The original common factor and both new common factors together divide the fixed shift. -/
theorem affine_congruence_all_common_factors_dvd {C B h L : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hL : B ∣ C*L-h) :
    gcd C B * (gcd L (B / gcd C B) * gcd ((C*L-h) / B) (C / gcd C B)) ∣ h := by
  have hD : gcd C B ≠ 0 := (monic_gcd_of_left_ne_zero hC.ne_zero).ne_zero
  have he := EuclideanDomain.mul_div_cancel' hD (affine_congruence_gcd_dvd hL)
  calc
    _ ∣ gcd C B*(h / gcd C B) :=
      mul_dvd_mul_left (gcd C B) (affine_congruence_common_factor_product_dvd hC hB hL)
    _ = h := he

/-- All three common-factor degree costs fit in the degree of the fixed nonzero shift. -/
theorem affine_congruence_common_factor_degree_bound {C B h L : F[X]}
    (hC : C.Monic) (hB : B.Monic) (hh : h ≠ 0) (hL : B ∣ C*L-h) :
    (gcd C B).natDegree + ((gcd L (B / gcd C B)).natDegree +
      (gcd ((C*L-h) / B) (C / gcd C B)).natDegree) ≤ h.natDegree := by
  obtain ⟨hD,hC₀,hB₀,_,_,_,_,_⟩ := monic_primitive_affine_gcd_properties hC hB
  have h1 : gcd L (B / gcd C B) ≠ 0 := gcd_ne_zero_of_right hB₀.ne_zero
  have h2 : gcd ((C*L-h) / B) (C / gcd C B) ≠ 0 :=
    gcd_ne_zero_of_right hC₀.ne_zero
  have ht := natDegree_le_of_dvd (affine_congruence_all_common_factors_dvd hC hB hL) hh
  simpa only [natDegree_mul hD.ne_zero (mul_ne_zero h1 h2), natDegree_mul h1 h2] using ht

/-- A safe degree bound for the possibly nonmonic quotient offset. -/
theorem natDegree_affine_congruence_offset_le {C B h L : F[X]} (hB : B.Monic) :
    ((C*L-h) / B).natDegree ≤
      max (C.natDegree+L.natDegree) h.natDegree-B.natDegree := by
  rw [← divByMonic_eq_div _ hB,natDegree_divByMonic _ hB]
  exact Nat.sub_le_sub_right ((natDegree_sub_le _ _).trans
    (max_le_max (natDegree_mul_le) le_rfl)) _

end ChowlaAndTwinPrimeOverFqT
