module

public import CFSG.Models
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.T1.UntwistedRank
import Mathlib
import CFSG.Adapters.TauCetiLieModels
import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherLinearOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.LinearTwoOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.UnitaryDiagonalOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalOddOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalPlusOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.OrthogonalMinusOuterOrder
import CFSG.LocalAnalysis.ComponentInitial.SymplecticPerfectCoverOuterPrime
import CFSG.Adapters.LieModelL3U3Torus

/-!
# T1: polylogarithmic bound on `|Out|` for the classical groups of Lie type

`index_conj_range_le_classical`: `|Out(d.Group)| ≤ C (rank + 1) (log₂ q + 1)` for classical `d`,
where `rank = NikolovSegal.T1.untwistedRank d.1`.

Adapted from `LieOut/Classical.lean` and `LieOut/Main.lean`: same corpus divisibility
statements, but the final estimates use `gcd(n, q ± 1) ≤ n` and `f ≤ log₂ q` instead of `≤ K`.

Blueprint node: `LieOuterPolylog`, classical part (`Outer/OutClassical`) in `BLUEPRINT.md`.
Main result: `index_conj_range_le_classical`, `|Out|` polylogarithmic for classical groups.
References: Kleidman–Liebeck (automorphisms of classical groups); Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037).
-/

public section

namespace NikolovSegal.KeyThm.T1

open NikolovSegal.Quasisimple.LieOut CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner)

/-- If `p ^ f ≤ K` for a prime `p`, then `f ≤ log₂ K`. -/
theorem le_log_two_of_pow_le {p f K : ℕ} (hp : p.Prime) (hK : p ^ f ≤ K) : f ≤ Nat.log 2 K :=
  Nat.le_log_of_pow_le (by norm_num)
    ((Nat.pow_le_pow_left hp.two_le f).trans hK)

/-- PSL, `n ≥ 3`. -/
theorem outer_psl_high {G : Type} [Group G] {n p f L : ℕ} (hn : 3 ≤ n)
    (h : StatedClassicalModel G .PSL n p f) (hL : f ≤ L) :
    (MulAut.conj (G := G)).range.index ≤ 24 * (n + 1) * L := by
  obtain ⟨⟨hp, hf, -⟩, k, hfield, hfinite, hk, ⟨e⟩⟩ := h
  letI : Field k := hfield
  letI : Finite k := hfinite
  have e' : G ≃* CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL n k :=
    (e.trans (projectiveSpecialLinearGroupEquivStatedProj n k).symm).trans
      (CFSG.LocalAnalysis.ComponentInitial.LinearCover.projectiveSpecialLinearEquivProjectiveSL n k)
  have hd := CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher.higher_linear_outer_order_divides_field_gcd_bound
    (p := p) (f := f) (n := n) hp hf hn hk
  rw [← Nat.card_congr (CFSG.ComponentClassification.OuterAutomorphisms.equivalence e').toEquiv]
    at hd
  have hpos : 0 < p ^ f - 1 := by
    have := Nat.one_lt_pow (by omega : f ≠ 0) hp.one_lt
    omega
  have hg : Nat.gcd n (p ^ f - 1) ≤ n := Nat.gcd_le_left _ (by omega)
  refine (idx_le (M := 2 * f * Nat.gcd n (p ^ f - 1)) ?_ le_rfl hd).trans ?_
  · exact Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ (by omega))
  · calc 2 * f * Nat.gcd n (p ^ f - 1) ≤ 2 * L * n := by gcongr
      _ ≤ 24 * (n + 1) * L := by nlinarith [Nat.zero_le L]

/-- PSL, `n = 2`. -/
theorem outer_psl_two {G : Type} [Group G] {p f L : ℕ}
    (h : StatedClassicalModel G .PSL 2 p f) (hL : f ≤ L) :
    (MulAut.conj (G := G)).range.index ≤ 24 * (2 + 1) * L := by
  obtain ⟨⟨hp, hf, -⟩, k, hfield, hfinite, hk, ⟨e⟩⟩ := h
  letI : Field k := hfield
  letI : Finite k := hfinite
  have hd := (CFSG.LocalAnalysis.ComponentInitial.linear_two_outer_order_divisor hp k hk).2 G
    ⟨e.trans (projectiveSpecialLinearGroupEquivStatedProj 2 k).symm⟩
  refine (idx_le (M := f * Nat.gcd 2 (p ^ f - 1)) ?_ le_rfl hd).trans ?_
  · exact Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ (by omega))
  · calc f * Nat.gcd 2 (p ^ f - 1) ≤ L * 2 := by
          gcongr; exact Nat.gcd_le_left _ (by omega)
      _ ≤ 24 * (2 + 1) * L := by omega

/-- PSU. -/
theorem outer_psu {G : Type} [Group G] {n p f L : ℕ}
    (h : StatedClassicalModel G .PSU n p f) (hL : f ≤ L) :
    (MulAut.conj (G := G)).range.index ≤ 24 * (n + 1) * L := by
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
  refine (idx_le (M := 2 * f * Nat.gcd n (p ^ f + 1)) ?_ le_rfl hd).trans ?_
  · exact Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ (by omega))
  · calc 2 * f * Nat.gcd n (p ^ f + 1) ≤ 2 * L * n := by
          gcongr
          exact Nat.gcd_le_left _ (by omega)
      _ ≤ 24 * (n + 1) * L := by nlinarith [Nat.zero_le L]

/-- PSp, rank `≥ 2`. -/
theorem outer_psp {G : Type} [Group G] {n p f L : ℕ}
    (h : StatedClassicalModel G .PSp n p f) (hL : f ≤ L) :
    (MulAut.conj (G := G)).range.index ≤ 24 * (n + 1) * L := by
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
    _ ≤ 24 * (n + 1) * L := by nlinarith [Nat.zero_le L]

/-- Outer automorphism bound `|Out| ≤ 24 (n+1) L` for the odd-dimensional orthogonal model, given `f ≤ L`. -/
theorem outer_pOmegaOdd {G : Type} [Group G] {n p f L : ℕ}
    (h : StatedClassicalModel G .POmegaOdd n p f) (hL : f ≤ L) :
    (MulAut.conj (G := G)).range.index ≤ 24 * (n + 1) * L := by
  have hf : 1 ≤ f := h.1.2.1
  refine (idx_le (M := 2 * f) (by omega) le_rfl
    (CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter.card_outer_dvd_of_pOmegaOdd G h)).trans ?_
  nlinarith [Nat.zero_le L, Nat.zero_le n]

/-- Outer automorphism bound `|Out| ≤ 24 (n+1) L` for the `Ω⁺` model, given `f ≤ L`. -/
theorem outer_pOmegaPlus {G : Type} [Group G] {n p f L : ℕ}
    (h : StatedClassicalModel G .POmegaPlus n p f) (hL : f ≤ L) :
    (MulAut.conj (G := G)).range.index ≤ 24 * (n + 1) * L := by
  have hp : p.Prime := h.1.1
  have hf : 1 ≤ f := h.1.2.1
  have hd := CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter.card_outer_dvd_of_pOmegaPlus G h
  refine (idx_le (M := Nat.gcd 4 ((p ^ f) ^ n - 1) * f * (if n = 4 then 6 else 2)) ?_ le_rfl
    hd).trans ?_
  · have hq : 0 < (p ^ f) ^ n - 1 := by
      have : 1 < (p ^ f) ^ n :=
        Nat.one_lt_pow (by have := h.1.2.2; omega) (Nat.one_lt_pow (by omega) hp.one_lt)
      omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by norm_num)) (by omega))
      (by split_ifs <;> norm_num)
  · have h4 : Nat.gcd 4 ((p ^ f) ^ n - 1) ≤ 4 := Nat.gcd_le_left _ (by norm_num)
    have h6 : (if n = 4 then 6 else 2) ≤ 6 := by split_ifs <;> norm_num
    calc _ ≤ 4 * L * 6 := by gcongr
      _ ≤ 24 * (n + 1) * L := by nlinarith [Nat.zero_le L, Nat.zero_le n]

/-- Outer automorphism bound `|Out| ≤ 24 (n+1) L` for the `Ω⁻` model, given `f ≤ L`. -/
theorem outer_pOmegaMinus {G : Type} [Group G] {n p f L : ℕ}
    (h : StatedClassicalModel G .POmegaMinus n p f) (hL : f ≤ L) :
    (MulAut.conj (G := G)).range.index ≤ 24 * (n + 1) * L := by
  have hf : 1 ≤ f := h.1.2.1
  have hd := CFSG.LocalAnalysis.ComponentInitial.OrthogonalOuter.card_outer_dvd_of_pOmegaMinus G h
  refine (idx_le (M := Nat.gcd 4 ((p ^ f) ^ n + 1) * f * 2) ?_ le_rfl hd).trans ?_
  · exact Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by norm_num)) (by omega))
      (by norm_num)
  · have h4 : Nat.gcd 4 ((p ^ f) ^ n + 1) ≤ 4 := Nat.gcd_le_left _ (by norm_num)
    calc _ ≤ 4 * L * 2 := by gcongr
      _ ≤ 24 * (n + 1) * L := by nlinarith [Nat.zero_le L, Nat.zero_le n]

open TauCeti in
/-- **Polylogarithmic bound on `|Out|` for the classical groups of Lie type**:
`|Out(d.Group)| ≤ C (rank + 1) (log₂ q + 1)`, `rank = untwistedRank d.1`. -/
theorem index_conj_range_le_classical : ∃ C : ℕ, ∀ d : TauCeti.ValidLieTypeIndex,
    NikolovSegal.Quasisimple.LieOut.IsClassicalIdx d.1 →
    (MulAut.conj (G := d.Group)).range.index ≤
      C * (NikolovSegal.T1.untwistedRank d.1 + 1) * (Nat.log 2 d.fieldOrder + 1) := by
  refine ⟨48, fun d hc => ?_⟩
  obtain ⟨K, hKd⟩ : ∃ K, d.fieldOrder = K := ⟨_, rfl⟩
  rw [hKd]
  have hd : d.fieldOrder ≤ K := hKd.le
  have hK : d.characteristic ^ d.fieldExponent ≤ K :=
    (ValidLieTypeIndex.fieldOrder_eq_characteristic_pow d) ▸ hd
  obtain ⟨idx, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  cases idx with
  | A r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C, LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have hL := le_log_two_of_pow_le q.prime_p hd
    have h := classical_of_lieModel (by omega) (CFSG.Models.lieModel_A r q hv (MulEquiv.refl _))
    have hL' : q.exponent ≤ Nat.log 2 K + 1 := by omega
    have key : (MulAut.conj (G := (ValidLieTypeIndex.Group ⟨.A r q, hv⟩))).range.index ≤
        24 * (r + 1 + 1) * (Nat.log 2 K + 1) := by
      rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
      · exact outer_psl_two h hL'
      · exact outer_psl_high (by omega) h hL'
    refine key.trans ?_
    simp only [NikolovSegal.T1.untwistedRank]
    exact Nat.mul_le_mul_right _ (by omega)
  | twistedA r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C, LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have h := classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_twistedA r q hv (MulEquiv.refl _))
    have hL := le_log_two_of_pow_le (ValidLieTypeIndex.characteristic_prime _) hK
    have := outer_psu h (by omega : _ ≤ Nat.log 2 K + 1)
    refine this.trans ?_
    simp only [NikolovSegal.T1.untwistedRank]
    exact Nat.mul_le_mul_right _ (by omega)
  | B r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C, LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have hL := le_log_two_of_pow_le q.prime_p hd
    have hL' : q.exponent ≤ Nat.log 2 K + 1 := by omega
    have key : (MulAut.conj (G := (ValidLieTypeIndex.Group ⟨.B r q, hv⟩))).range.index ≤
        24 * (r + 1) * (Nat.log 2 K + 1) := by
      rcases CFSG.Models.lieModel_B r q hv (MulEquiv.refl _) with h | h
      · exact outer_psp (classical_of_lieModel (by omega) h) hL'
      · exact outer_pOmegaOdd (classical_of_lieModel (by omega) h) hL'
    refine key.trans ?_
    simp only [NikolovSegal.T1.untwistedRank]
    exact Nat.mul_le_mul_right _ (by omega)
  | C r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C, LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have hL := le_log_two_of_pow_le q.prime_p hd
    have := outer_psp (classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_C r q hv (MulEquiv.refl _))) (by omega : q.exponent ≤ Nat.log 2 K + 1)
    refine this.trans ?_
    simp only [NikolovSegal.T1.untwistedRank]
    exact Nat.mul_le_mul_right _ (by omega)
  | D r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C, LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have hL := le_log_two_of_pow_le q.prime_p hd
    have := outer_pOmegaPlus (classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_D r q hv (MulEquiv.refl _))) (by omega : q.exponent ≤ Nat.log 2 K + 1)
    refine this.trans ?_
    simp only [NikolovSegal.T1.untwistedRank]
    exact Nat.mul_le_mul_right _ (by omega)
  | twistedD r q =>
    dsimp only at hr
    simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_A, LieTypeIndex.fieldOrder_twistedA, LieTypeIndex.fieldOrder_B, LieTypeIndex.fieldOrder_C, LieTypeIndex.fieldOrder_D, LieTypeIndex.fieldOrder_twistedD, PrimePower.card_def] at hd
    have hL := le_log_two_of_pow_le q.prime_p hd
    have := outer_pOmegaMinus (classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_twistedD r q hv (MulEquiv.refl _))) (by omega : q.exponent ≤ Nat.log 2 K + 1)
    refine this.trans ?_
    simp only [NikolovSegal.T1.untwistedRank]
    exact Nat.mul_le_mul_right _ (by omega)
  | _ => exact hc.elim

end NikolovSegal.KeyThm.T1
