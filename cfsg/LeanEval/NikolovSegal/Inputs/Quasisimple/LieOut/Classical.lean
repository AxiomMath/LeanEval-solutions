module

public import CFSG.Open.StatedDefs
import Mathlib
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherLinearOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.LinearTwoOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.UnitaryDiagonalOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalOddOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalPlusOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalMinusOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.SymplecticPerfectCoverOuterPrime
import CFSG.Adapters.LieModelL3U3Torus

/-!
# `|Out|` bounds for the classical families over fields of bounded order (node `qs-lie-out`)
-/

public section

namespace NikolovSegal.Quasisimple.LieOut

open CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

theorem index_conj_eq_card_outer (G : Type) [Group G] :
    (MulAut.conj (G := G)).range.index = Nat.card (Outer G) := rfl

theorem index_le_of_card_outer_dvd {G : Type} [Group G] {M : ℕ} (hM : 0 < M)
    (h : Nat.card (Outer G) ∣ M) : (MulAut.conj (G := G)).range.index ≤ M := by
  rw [index_conj_eq_card_outer]
  exact Nat.le_of_dvd hM h

theorem exponent_le {p f K : ℕ} (hp : p.Prime) (hK : p ^ f ≤ K) : f ≤ K :=
  (Nat.lt_pow_self hp.one_lt).le.trans hK

theorem idx_le {G : Type} [Group G] {M B : ℕ} (hM : 0 < M) (hB : M ≤ B)
    (h : Nat.card (Outer G) ∣ M) : (MulAut.conj (G := G)).range.index ≤ B :=
  (index_le_of_card_outer_dvd hM h).trans hB

/-- PSL, `n ≥ 3`. -/
theorem psl_high {G : Type} [Group G] {n p f K : ℕ} (hn : 3 ≤ n)
    (h : StatedClassicalModel G .PSL n p f) (hK : p ^ f ≤ K) :
    (MulAut.conj (G := G)).range.index ≤ 2 * K * K := by
  obtain ⟨⟨hp, hf, -⟩, k, hfield, hfinite, hk, ⟨e⟩⟩ := h
  letI : Field k := hfield
  letI : Finite k := hfinite
  have e' : G ≃* CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL n k :=
    (e.trans (projectiveSpecialLinearGroupEquivStatedProj n k).symm).trans
      (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL n k)
  open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher in
  have hd := higher_linear_outer_order_divides_field_gcd_bound
    (p := p) (f := f) (n := n) hp hf hn hk
  rw [← Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e').toEquiv]
    at hd
  have hfK := exponent_le hp hK
  have hpos : 0 < p ^ f - 1 := by
    have := Nat.one_lt_pow (by omega : f ≠ 0) hp.one_lt
    omega
  have hg : Nat.gcd n (p ^ f - 1) ≤ K := (Nat.gcd_le_right _ hpos).trans (by omega)
  refine idx_le (M := 2 * f * Nat.gcd n (p ^ f - 1)) ?_ ?_ hd
  · exact Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ (by omega))
  · calc 2 * f * Nat.gcd n (p ^ f - 1) ≤ 2 * K * K := by gcongr

/-- PSL, `n = 2`. -/
theorem psl_two {G : Type} [Group G] {p f K : ℕ}
    (h : StatedClassicalModel G .PSL 2 p f) (hK : p ^ f ≤ K) :
    (MulAut.conj (G := G)).range.index ≤ 2 * K := by
  obtain ⟨⟨hp, hf, -⟩, k, hfield, hfinite, hk, ⟨e⟩⟩ := h
  letI : Field k := hfield
  letI : Finite k := hfinite
  have hd := (CFSG.LocalAnalysis.ComponentInitial.linear_two_outer_order_divisor hp k hk).2 G
    ⟨e.trans (projectiveSpecialLinearGroupEquivStatedProj 2 k).symm⟩
  have hfK := exponent_le hp hK
  refine idx_le (M := f * Nat.gcd 2 (p ^ f - 1)) ?_ ?_ hd
  · exact Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ (by omega))
  · calc f * Nat.gcd 2 (p ^ f - 1) ≤ K * 2 := by
          gcongr; exact Nat.gcd_le_left _ (by omega)
      _ = 2 * K := by ring


/-- PSU, `n ≥ 3`. -/
theorem psu {G : Type} [Group G] {n p f K : ℕ}
    (h : StatedClassicalModel G .PSU n p f) (hK : p ^ f ≤ K) :
    (MulAut.conj (G := G)).range.index ≤ 2 * K * (K + 1) := by
  obtain ⟨⟨hp, hf, hn, hne⟩, k, hfield, hfinite, hk, ⟨e⟩⟩ := h
  letI : Field k := hfield
  letI : Finite k := hfinite
  have hU : CFSG.LocalAnalysis.ComponentInitial.UnitaryFieldData p f k :=
    ⟨hp, hf, by rw [hk, ← pow_mul, mul_comm]⟩
  have hq : ¬ (n = 3 ∧ p ^ f = 2) := by
    rintro ⟨h1, h2⟩
    exact hne (by rw [h1, h2])
  have hout :=
    CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher.unitary_full_diagonal_outer_order hU hn hq
  have e' : G ≃* CFSG.ClassicalGroups.UnitaryFlag.unitaryPSU hU n :=
    e.trans (CFSG.ClassicalGroups.UnitaryFlag.unitaryPSUEquiv hU (n := n) (by omega)).symm
  have hd : Nat.card (Outer G) ∣ 2 * f * Nat.gcd n (p ^ f + 1) := by
    rw [Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e').toEquiv]
    exact hout.2.2.2.2.1.symm ▸ dvd_rfl
  have hfK := exponent_le hp hK
  refine idx_le (M := 2 * f * Nat.gcd n (p ^ f + 1)) ?_ ?_ hd
  · exact Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ (by omega))
  · calc 2 * f * Nat.gcd n (p ^ f + 1) ≤ 2 * K * (K + 1) := by
          gcongr
          exact (Nat.gcd_le_right _ (by omega)).trans (by omega)

/-- PSp, rank `≥ 2`. -/
theorem psp {G : Type} [Group G] {n p f K : ℕ}
    (h : StatedClassicalModel G .PSp n p f) (hK : p ^ f ≤ K) :
    (MulAut.conj (G := G)).range.index ≤ 4 * K := by
  obtain ⟨⟨hp, hf, hn, -⟩, k, hfield, hfinite, hk, ⟨e⟩⟩ := h
  letI : Field k := hfield
  letI : Finite k := hfinite
  haveI : NeZero n := ⟨by omega⟩
  open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher in
  have hI := relIndex_inner_spLinearAutGroup_dvd (r := n) (K := k) hp hf hk
  open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher in
  have hD := relIndex_spLinearAutGroup_dvd (r := n) (K := k) hp hf hk
  open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher in
  have hE := index_spSemilinearAutGroup_dvd_two (r := n) (K := k) hn
  open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher in
  have hID : inner (StatedProj (StatedSp n k)) ≤ spLinearAutGroup n k := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := proj_surjective x
    rw [← conjAut_statedSp]
    exact conjAut_mem_spLinearAutGroup _
  open CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher in
  have hDE : spLinearAutGroup n k ≤ spSemilinearAutGroup n k :=
    spLinearAutGroup_le_spSemilinearAutGroup
  have hfK := exponent_le hp hK
  have h1 : (inner (StatedProj (StatedSp n k))).index =
      (inner (StatedProj (StatedSp n k))).relIndex (spLinearAutGroup n k) *
        ((spLinearAutGroup n k).relIndex (spSemilinearAutGroup n k) *
          (spSemilinearAutGroup n k).index) := by
    rw [Subgroup.relIndex_mul_index hDE, Subgroup.relIndex_mul_index hID]
  have hc : Nat.card (Outer G) = (inner (StatedProj (StatedSp n k))).index :=
    (Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e).toEquiv)
  have hI2 : (inner (StatedProj (StatedSp n k))).relIndex (spLinearAutGroup n k) ≤ 2 :=
    (Nat.le_of_dvd (by norm_num) hI).trans (Nat.gcd_le_left _ (by norm_num))
  have hD2 : (spLinearAutGroup n k).relIndex (spSemilinearAutGroup n k) ≤ f :=
    Nat.le_of_dvd (by omega) hD
  have hE2 : (spSemilinearAutGroup n k).index ≤ 2 := Nat.le_of_dvd (by norm_num) hE
  rw [index_conj_eq_card_outer, hc, h1]
  calc _ ≤ 2 * (f * 2) := by gcongr
    _ ≤ 4 * K := by omega


theorem pOmegaOdd {G : Type} [Group G] {n p f K : ℕ}
    (h : StatedClassicalModel G .POmegaOdd n p f) (hK : p ^ f ≤ K) :
    (MulAut.conj (G := G)).range.index ≤ 2 * K := by
  have hp : p.Prime := h.1.1
  have hf : 1 ≤ f := h.1.2.1
  have := exponent_le hp hK
  refine idx_le (M := 2 * f) (by omega) (by omega)
    (CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter.card_outer_dvd_of_pOmegaOdd G h)

theorem pOmegaPlus {G : Type} [Group G] {n p f K : ℕ}
    (h : StatedClassicalModel G .POmegaPlus n p f) (hK : p ^ f ≤ K) :
    (MulAut.conj (G := G)).range.index ≤ 24 * K := by
  have hp : p.Prime := h.1.1
  have hf : 1 ≤ f := h.1.2.1
  have := exponent_le hp hK
  have hd := CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter.card_outer_dvd_of_pOmegaPlus G h
  have hq : 0 < (p ^ f) ^ n - 1 := by
    have h3 : 0 < n := by have := h.1.2.2; omega
    have : 1 < (p ^ f) ^ n :=
      Nat.one_lt_pow (by omega) (Nat.one_lt_pow (by omega) hp.one_lt)
    omega
  refine idx_le (M := Nat.gcd 4 ((p ^ f) ^ n - 1) * f * (if n = 4 then 6 else 2)) ?_ ?_ hd
  · exact Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by norm_num)) (by omega))
      (by split_ifs <;> norm_num)
  · have h4 : Nat.gcd 4 ((p ^ f) ^ n - 1) ≤ 4 := Nat.gcd_le_left _ (by norm_num)
    have h6 : (if n = 4 then 6 else 2) ≤ 6 := by split_ifs <;> norm_num
    calc _ ≤ 4 * K * 6 := by gcongr
      _ = 24 * K := by ring

theorem pOmegaMinus {G : Type} [Group G] {n p f K : ℕ}
    (h : StatedClassicalModel G .POmegaMinus n p f) (hK : p ^ f ≤ K) :
    (MulAut.conj (G := G)).range.index ≤ 8 * K := by
  have hp : p.Prime := h.1.1
  have hf : 1 ≤ f := h.1.2.1
  have := exponent_le hp hK
  have hd := CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter.card_outer_dvd_of_pOmegaMinus G h
  refine idx_le (M := Nat.gcd 4 ((p ^ f) ^ n + 1) * f * 2) ?_ ?_ hd
  · exact Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by norm_num)) (by omega))
      (by norm_num)
  · have h4 : Nat.gcd 4 ((p ^ f) ^ n + 1) ≤ 4 := Nat.gcd_le_left _ (by norm_num)
    calc _ ≤ 4 * K * 2 := by gcongr
      _ = 8 * K := by ring

end NikolovSegal.Quasisimple.LieOut
