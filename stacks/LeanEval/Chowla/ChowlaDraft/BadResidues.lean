import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiniteCounting

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Equal-size monic residue fibers and the elementary bad-residue bound. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F]

/-- Division by a monic modulus preserves monicity when its degree is not too large. -/
theorem monic_divByMonic_of_natDegree_le {f P : F[X]} (hf : f.Monic) (hP : P.Monic)
    (hd : P.natDegree ≤ f.natDegree) : (f /ₘ P).Monic := by
  change (f /ₘ P).leadingCoeff = 1
  rw [leadingCoeff_divByMonic_of_monic hP, hf.leadingCoeff]
  rwa [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hf.ne_zero, Nat.cast_le]

/-- Each fixed remainder below `P` parametrizes a monic degree stratum by a smaller one. -/
noncomputable def monicResidueEquiv {P : F[X]} (hP : P.Monic) {d : ℕ}
    (hd : P.natDegree ≤ d) (r : F[X]) (hr : r.degree < P.degree) :
    {f : F[X] // f.Monic ∧ f.natDegree = d ∧ f %ₘ P = r} ≃
      {g : F[X] // g.Monic ∧ g.natDegree = d - P.natDegree} where
  toFun f := ⟨f.val /ₘ P,
    monic_divByMonic_of_natDegree_le f.prop.1 hP (f.prop.2.1.symm ▸ hd),
    by rw [natDegree_divByMonic _ hP, f.prop.2.1]⟩
  invFun g := by
    have hg : (P * g.val).Monic := hP.mul g.prop.1
    have hdeg : (P * g.val).natDegree = d := by
      rw [natDegree_mul hP.ne_zero g.prop.1.ne_zero, g.prop.2, Nat.add_sub_of_le hd]
    have hr' : r.degree < (P * g.val).degree := by
      apply lt_of_lt_of_le hr
      rw [degree_eq_natDegree hP.ne_zero, degree_eq_natDegree hg.ne_zero, hdeg]
      exact_mod_cast hd
    refine ⟨r + P * g.val, hg.add_of_right hr', ?_, ?_⟩
    · rw [natDegree_add_eq_right_of_degree_lt hr', hdeg]
    · rw [add_modByMonic, self_mul_modByMonic hP, add_zero,
        (modByMonic_eq_self_iff hP).mpr hr]
  left_inv f := by
    apply Subtype.ext
    change r + P * (f.val /ₘ P) = f.val
    exact (congrArg (fun t : F[X] => t + P * (f.val /ₘ P)) f.prop.2.2.symm).trans
      (modByMonic_add_div f.val P)
  right_inv g := by
    apply Subtype.ext
    change (r + P * g.val) /ₘ P = g.val
    have hm : (r + P * g.val) %ₘ P = r := by
      rw [add_modByMonic, self_mul_modByMonic hP, add_zero,
        (modByMonic_eq_self_iff hP).mpr hr]
    have h := modByMonic_add_div (r + P * g.val) P
    rw [hm] at h
    exact mul_left_cancel₀ hP.ne_zero (add_left_cancel (h.trans (by ring)))

/-- Every residue contains exactly `q^(d-deg P)` monic degree-`d` polynomials. -/
theorem ncard_monic_residue {P : F[X]} (hP : P.Monic) {d : ℕ}
    (hd : P.natDegree ≤ d) (r : F[X]) (hr : r.degree < P.degree) :
    {f : F[X] | f.Monic ∧ f.natDegree = d ∧ f %ₘ P = r}.ncard =
      Nat.card F ^ (d - P.natDegree) := by
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (monicResidueEquiv hP hd r hr)).trans (card_monic_natDegree _)

/-- Shifted divisibility is a fixed residue condition, even for shifts of arbitrarily high degree. -/
theorem dvd_add_iff_modByMonic_eq {P : F[X]} (hP : P.Monic) (f h : F[X]) :
    P ∣ f + h ↔ f %ₘ P = (-h) %ₘ P := by
  rw [← modByMonic_eq_zero_iff_dvd hP, add_modByMonic, neg_modByMonic,
    add_eq_zero_iff_eq_neg]

/-- A single shifted divisibility condition occupies exactly one monic residue fiber. -/
theorem ncard_monic_dvd_add {P : F[X]} (hP : P.Monic) {d : ℕ}
    (hd : P.natDegree ≤ d) (h : F[X]) :
    {f : F[X] | f.Monic ∧ f.natDegree = d ∧ P ∣ f + h}.ncard =
      Nat.card F ^ (d - P.natDegree) := by
  simp_rw [dvd_add_iff_modByMonic_eq hP]
  exact ncard_monic_residue hP hd _ (degree_modByMonic_lt _ hP)

/-- Residues forbidden by at least one shift. -/
def badQuotientResidues {ι : Type*} (P : F[X]) (h : ι → F[X]) : Set (AdjoinRoot P) :=
  {z | ∃ i, AdjoinRoot.mk P (h i) + z = 0}

/-- The forbidden residues are precisely the negatives of the shifted residue classes. -/
theorem badQuotientResidues_eq_range {ι : Type*} (P : F[X]) (h : ι → F[X]) :
    badQuotientResidues P h = Set.range (fun i => -AdjoinRoot.mk P (h i)) := by
  ext z
  simp only [badQuotientResidues, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (eq_neg_of_add_eq_zero_right hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, add_neg_cancel _⟩

/-- At most one quotient residue is forbidden by each shift. -/
theorem ncard_badQuotientResidues_le {ι : Type*} [Finite ι]
    (P : F[X]) (h : ι → F[X]) :
    (badQuotientResidues P h).ncard ≤ Nat.card ι := by
  rw [badQuotientResidues_eq_range, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans_eq (Set.ncard_univ _)

/-- The quotient formulation agrees with shifted polynomial divisibility. -/
theorem mk_mem_badQuotientResidues_iff {ι : Type*} (P f : F[X]) (h : ι → F[X]) :
    AdjoinRoot.mk P f ∈ badQuotientResidues P h ↔ ∃ i, P ∣ f + h i := by
  simp only [badQuotientResidues, Set.mem_ofPred_eq]
  simp_rw [← map_add, AdjoinRoot.mk_eq_zero, add_comm (h _) f]

/-- Union bound for bad monic polynomials. Irreducibility of the modulus and distinctness
of the shifts are unnecessary; `P=1` and `d=deg P` are included. -/
theorem ncard_monic_bad_dvd_add_le [Finite F] {ι : Type*} [Finite ι]
    {P : F[X]} (hP : P.Monic) {d : ℕ} (hd : P.natDegree ≤ d) (h : ι → F[X]) :
    {f : F[X] | f.Monic ∧ f.natDegree = d ∧ ∃ i, P ∣ f + h i}.ncard ≤
      Nat.card ι * Nat.card F ^ (d - P.natDegree) := by
  classical
  let := Fintype.ofFinite ι
  have he : {f : F[X] | f.Monic ∧ f.natDegree = d ∧ ∃ i, P ∣ f + h i} =
      ⋃ i, {f : F[X] | f.Monic ∧ f.natDegree = d ∧ P ∣ f + h i} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    aesop
  rw [he]
  calc
    _ ≤ ∑ i, {f : F[X] | f.Monic ∧ f.natDegree = d ∧ P ∣ f + h i}.ncard :=
      Set.ncard_iUnion_le_of_fintype _
    _ = Nat.card ι * Nat.card F ^ (d - P.natDegree) := by
      simp only [ncard_monic_dvd_add hP hd, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.cast_id]

end ChowlaAndTwinPrimeOverFqT
