import Mathlib
import LeanEval.Chowla.ChowlaDraft.AvoidingPrime
import LeanEval.Chowla.ChowlaDraft.BadResidues
import LeanEval.Chowla.ChowlaDraft.MobiusBounds

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Conditional reduction of a bounded-weight correlation to its good residue classes. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial Filter
open scoped BigOperators Asymptotics Classical

variable {F : Type*} [Field F] [Finite F]

/-- An arbitrary integer weight summed over one monic degree stratum. -/
noncomputable def monicWeightSum (w : F[X] → ℤ) (d : ℕ) : ℤ :=
  ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, w f.val

/-- The part of a monic degree stratum with a prescribed polynomial remainder. -/
noncomputable def monicResidueWeightSum (P r : F[X]) (w : F[X] → ℤ) (d : ℕ) : ℤ := by
  classical
  exact ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d},
    if f.val %ₘ P = r then w f.val else 0

/-- A representative is good if none of the shifted numerators is divisible by the modulus. -/
def goodResidue {k : ℕ} (P : F[X]) (h : Fin k → F[X]) (r : F[X]) : Prop :=
  ∀ i, ¬P ∣ h i + r

/-- Aggregate of the good residue sums, with the modulus fixed. -/
noncomputable def goodResidueWeightSum {k : ℕ} (P : F[X]) (h : Fin k → F[X])
    (w : F[X] → ℤ) (d : ℕ) : ℤ := by
  classical
  exact ∑' r : degreeLT F P.natDegree,
    if goodResidue P h r.val then monicResidueWeightSum P r.val w d else 0

/-- Sum supported on polynomials excluded by at least one shifted divisibility condition. -/
noncomputable def badResidueWeightSum {k : ℕ} (P : F[X]) (h : Fin k → F[X])
    (w : F[X] → ℤ) (d : ℕ) : ℤ := by
  classical
  exact ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d},
    if ∃ i, P ∣ f.val + h i then w f.val else 0

private theorem finite_residue_type (P : F[X]) : Finite (degreeLT F P.natDegree) :=
  Finite.of_equiv (Fin P.natDegree → F) (degreeLTEquiv F P.natDegree).toEquiv.symm

omit [Finite F] in
/-- Goodness depends only on the remainder of a polynomial. -/
theorem goodResidue_modByMonic_iff {P : F[X]} (hP : P.Monic) {k : ℕ}
    (h : Fin k → F[X]) (f : F[X]) :
    goodResidue P h (f %ₘ P) ↔ ¬∃ i, P ∣ f + h i := by
  have hmod : (f %ₘ P) %ₘ P = f %ₘ P :=
    (modByMonic_eq_self_iff hP).mpr (degree_modByMonic_lt _ hP)
  simp only [goodResidue, not_exists, add_comm (h _),
    dvd_add_iff_modByMonic_eq hP, hmod]

/-- Summing the good residue fibers is the same as discarding the bad polynomials. -/
theorem goodResidueWeightSum_eq {P : F[X]} (hP : P.Monic) {k : ℕ}
    (h : Fin k → F[X]) (w : F[X] → ℤ) (d : ℕ) :
    goodResidueWeightSum P h w d =
      ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d},
        if ¬∃ i, P ∣ f.val + h i then w f.val else 0 := by
  classical
  let := Fintype.ofFinite {f : F[X] // f.Monic ∧ f.natDegree = d}
  let : Finite (degreeLT F P.natDegree) := finite_residue_type P
  let := Fintype.ofFinite (degreeLT F P.natDegree)
  simp only [goodResidueWeightSum, monicResidueWeightSum, tsum_fintype]
  have hin (r : degreeLT F P.natDegree) :
      (if goodResidue P h r.val then
          ∑ f : {f : F[X] // f.Monic ∧ f.natDegree = d},
            if f.val %ₘ P = r.val then w f.val else 0
        else 0) =
      ∑ f : {f : F[X] // f.Monic ∧ f.natDegree = d},
        if f.val %ₘ P = r.val then
          (if goodResidue P h r.val then w f.val else 0) else 0 := by
    by_cases hr : goodResidue P h r.val <;> simp [hr]
  simp_rw [hin]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  let r₀ : degreeLT F P.natDegree := ⟨f.val %ₘ P, mem_degreeLT.mpr (by
    simpa only [degree_eq_natDegree hP.ne_zero] using degree_modByMonic_lt f.val hP)⟩
  have he (r : degreeLT F P.natDegree) : f.val %ₘ P = r.val ↔ r₀ = r :=
    ⟨fun hh => Subtype.ext hh, fun hh => congrArg Subtype.val hh⟩
  simp_rw [he]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [show goodResidue P h r₀.val ↔ ¬∃ i, P ∣ f.val + h i from
    goodResidue_modByMonic_iff hP h f.val]
  split_ifs <;> rfl

/-- Exact good/bad decomposition of every monic-degree weighted sum. -/
theorem monicWeightSum_eq_good_add_bad {P : F[X]} (hP : P.Monic) {k : ℕ}
    (h : Fin k → F[X]) (w : F[X] → ℤ) (d : ℕ) :
    monicWeightSum w d = goodResidueWeightSum P h w d + badResidueWeightSum P h w d := by
  classical
  let := Fintype.ofFinite {f : F[X] // f.Monic ∧ f.natDegree = d}
  rw [goodResidueWeightSum_eq hP]
  simp only [monicWeightSum, badResidueWeightSum, tsum_fintype, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases hb : ∃ i, P ∣ f.val + h i <;> simp [hb]

/-- The bad contribution is bounded by the count of bad polynomials. -/
theorem norm_badResidueWeightSum_le {P : F[X]} (hP : P.Monic) {k d : ℕ}
    (hd : P.natDegree ≤ d) (h : Fin k → F[X]) (w : F[X] → ℤ)
    (hw : ∀ f, ‖w f‖ ≤ 1) :
    ‖badResidueWeightSum P h w d‖ ≤ (k : ℝ) * (Nat.card F : ℝ) ^ (d - P.natDegree) := by
  classical
  let A := {f : F[X] // f.Monic ∧ f.natDegree = d}
  let := Fintype.ofFinite A
  let B : A → Prop := fun f => ∃ i, P ∣ f.val + h i
  let e : {f : A // B f} ≃
      {f : F[X] // f.Monic ∧ f.natDegree = d ∧ ∃ i, P ∣ f + h i} := {
    toFun := fun f => ⟨f.val.val, f.val.prop.1, f.val.prop.2, f.prop⟩
    invFun := fun f => ⟨⟨f.val, f.prop.1, f.prop.2.1⟩, f.prop.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hc : (Finset.univ.filter B).card ≤ k * Nat.card F ^ (d - P.natDegree) := by
    have ht := ncard_monic_bad_dvd_add_le hP hd h
    rw [Nat.card_fin] at ht
    rw [← Nat.card_coe_set_eq] at ht
    have ht' := (Nat.card_congr e).le.trans ht
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using ht'
  unfold badResidueWeightSum
  rw [tsum_fintype]
  calc
    _ ≤ ∑ f : A, if B f then (1 : ℝ) else 0 := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro f hf
      by_cases hb : B f <;> simp [B, hb, hw f.val]
    _ = ((Finset.univ.filter B).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    _ ≤ (k : ℝ) * (Nat.card F : ℝ) ^ (d - P.natDegree) := by exact_mod_cast hc

/-- Finitely many good residue estimates combine without any uniformity in the modulus. -/
theorem goodResidueWeightSum_isLittleO {P : F[X]} {k : ℕ}
    (h : Fin k → F[X]) (w : F[X] → ℤ)
    (hgood : ∀ r : degreeLT F P.natDegree, goodResidue P h r.val →
      monicResidueWeightSum P r.val w =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d)) :
    goodResidueWeightSum P h w =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  classical
  let : Finite (degreeLT F P.natDegree) := finite_residue_type P
  let := Fintype.ofFinite (degreeLT F P.natDegree)
  have he : goodResidueWeightSum P h w = fun d =>
      ∑ r : degreeLT F P.natDegree,
        if goodResidue P h r.val then monicResidueWeightSum P r.val w d else 0 := by
    funext d
    exact tsum_fintype _
  rw [he]
  apply Asymptotics.IsLittleO.fun_sum
  intro r hr
  by_cases hg : goodResidue P h r.val
  · simpa only [hg, ite_true] using hgood r hg
  · simp only [hg, ite_false]
    exact Asymptotics.isLittleO_zero _ _

/-- Two-stage limiting argument: cancellation in good classes for each fixed avoiding
prime suffices, because the bad density tends to zero as the prime degree increases.
The good-residue cancellation hypothesis is explicit. -/
theorem monicWeightSum_isLittleO_of_good_residues {k : ℕ}
    (h : Fin k → F[X]) (w : F[X] → ℤ) (hw : ∀ f, ‖w f‖ ≤ 1)
    {Q : F[X]} (hQ : Q ≠ 0)
    (hgood : ∀ P : F[X], P.Monic → Irreducible P → ¬P ∣ Q →
      ∀ r : degreeLT F P.natDegree, goodResidue P h r.val →
        monicResidueWeightSum P r.val w =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d)) :
    monicWeightSum w =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  classical
  let := Fintype.ofFinite F
  have hq : 1 < (Nat.card F : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq0 : 0 ≤ (Nat.card F : ℝ) := Nat.cast_nonneg _
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt ((k : ℝ) / (c / 2)) hq
  obtain ⟨P, hP, hiP, hPQ, hLP⟩ := exists_large_monic_irreducible_not_dvd hQ L
  have hkP : (k : ℝ) ≤ (c / 2) * (Nat.card F : ℝ)^P.natDegree := by
    have hp := pow_le_pow_right₀ hq.le hLP.le
    have ht := (div_lt_iff₀ hc2).mp (hL.trans_le hp)
    exact le_of_lt (by simpa only [mul_comm] using ht)
  have hg := goodResidueWeightSum_isLittleO h w (hgood P hP hiP hPQ)
  filter_upwards [Asymptotics.isLittleO_iff.mp hg hc2,
    eventually_ge_atTop P.natDegree] with d hgd hPd
  have heq : ‖(Nat.card F : ℝ)^d‖ = (Nat.card F : ℝ)^d :=
    Real.norm_of_nonneg (pow_nonneg hq0 _)
  rw [heq] at hgd ⊢
  rw [monicWeightSum_eq_good_add_bad hP h w d]
  calc
    _ ≤ ‖goodResidueWeightSum P h w d‖ + ‖badResidueWeightSum P h w d‖ := norm_add_le _ _
    _ ≤ (c / 2) * (Nat.card F : ℝ)^d +
        (k : ℝ) * (Nat.card F : ℝ)^(d-P.natDegree) :=
      add_le_add hgd (norm_badResidueWeightSum_le hP hPd h w hw)
    _ ≤ (c / 2) * (Nat.card F : ℝ)^d +
        ((c / 2) * (Nat.card F : ℝ)^P.natDegree) * (Nat.card F : ℝ)^(d-P.natDegree) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hkP (pow_nonneg hq0 _)) _
    _ = c * (Nat.card F : ℝ)^d := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hPd]
      ring

omit [Finite F] in
/-- A nonzero fixed polynomial packages all nonzero pairwise shift differences. -/
theorem exists_nonzero_shift_difference_multiple {k : ℕ} (h : Fin k → F[X]) :
    ∃ Q : F[X], Q ≠ 0 ∧ ∀ i j, h i ≠ h j → h i - h j ∣ Q := by
  classical
  let S := Finset.univ.filter (fun ij : Fin k × Fin k => h ij.1 ≠ h ij.2)
  refine ⟨∏ ij ∈ S, (h ij.1 - h ij.2), ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr (fun ij hij =>
      sub_ne_zero.mpr (Finset.mem_filter.mp hij).2)
  · intro i j hij
    exact Finset.dvd_prod_of_mem (fun ij : Fin k × Fin k => h ij.1 - h ij.2)
      (a := (i, j)) (s := S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)

/-- Conditional good-residue reduction with the avoidance condition stated directly on
pairwise differences. No quantitative rate uniform in the modulus is assumed. -/
theorem monicWeightSum_isLittleO_of_good_avoiding_residues {k : ℕ}
    (h : Fin k → F[X]) (w : F[X] → ℤ) (hw : ∀ f, ‖w f‖ ≤ 1)
    (hgood : ∀ P : F[X], P.Monic → Irreducible P →
      (∀ i j, h i ≠ h j → ¬P ∣ h i - h j) →
      ∀ r : degreeLT F P.natDegree, (∀ i, IsCoprime P (h i + r.val)) →
        monicResidueWeightSum P r.val w =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d)) :
    monicWeightSum w =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  obtain ⟨Q, hQ, hdiv⟩ := exists_nonzero_shift_difference_multiple h
  apply monicWeightSum_isLittleO_of_good_residues h w hw hQ
  intro P hP hiP hPQ r hr
  apply hgood P hP hiP
  · intro i j hij hPij
    exact hPQ (hPij.trans (hdiv i j hij))
  · intro i
    exact (hiP.isCoprime_or_dvd (h i + r.val)).resolve_right (hr i)

/-- The Möbius degree correlation follows from cancellation in each fixed good residue.
This theorem is conditional: its residue-cancellation assumption is not discharged here. -/
theorem degreeCorrelation_isLittleO_of_good_residues {k : ℕ} (h : Fin k → F[X])
    (hgood : ∀ P : F[X], P.Monic → Irreducible P →
      (∀ i j, h i ≠ h j → ¬P ∣ h i - h j) →
      ∀ r : degreeLT F P.natDegree, (∀ i, IsCoprime P (h i + r.val)) →
        monicResidueWeightSum P r.val
          (fun f => ∏ i, UniqueFactorizationMonoid.moebius (f + h i))
          =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d)) :
    Submission.ChowlaAndTwinPrimeOverFqT.degreeCorrelation h
      =o[atTop] (fun d : ℕ => (Nat.card F : ℝ)^d) := by
  exact monicWeightSum_isLittleO_of_good_avoiding_residues h _
    (fun f => Submission.ChowlaAndTwinPrimeOverFqT.norm_prod_moebius_le_one _) hgood

end ChowlaAndTwinPrimeOverFqT
