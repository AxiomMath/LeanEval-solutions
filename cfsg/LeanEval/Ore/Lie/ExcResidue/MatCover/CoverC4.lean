module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverB4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Table4
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Glue, part C over `GF4`: the cover theorem from a verified table
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

lemma lowUB_spec {n : ℕ} {M : Matrix (Fin n) (Fin n) GF4} (h : lowUB M = true) :
    (∀ i j : Fin n, i < j → M i j = 0) ∧ ∀ i, M i i = 1 := by
  simp only [lowUB, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rcases (h i j).1 with h1 | h1
    · exact absurd (Fin.lt_def.mp hij) h1
    · exact h1
  · rcases (h i i).2 with h1 | h1
    · exact absurd rfl h1
    · exact h1

lemma upDB_spec {n : ℕ} {M : Matrix (Fin n) (Fin n) GF4} (h : upDB M = true) :
    (∀ i j : Fin n, j < i → M i j = 0) ∧ ∏ i, M i i = 1 := by
  simp only [upDB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  refine ⟨fun i j hij => ?_, h.2⟩
  rcases h.1 i j with h1 | h1
  · exact absurd (Fin.lt_def.mp hij) h1
  · exact h1

lemma det_LU {n : ℕ} {L U : Matrix (Fin n) (Fin n) GF4} (hL : lowUB L = true)
    (hU : upDB U = true) : (L * U).det = 1 := by
  obtain ⟨hL1, hL2⟩ := lowUB_spec hL
  obtain ⟨hU1, hU2⟩ := upDB_spec hU
  rw [Matrix.det_mul, Matrix.det_of_lowerTriangular L (fun i j hij => hL1 i j hij),
    Matrix.det_of_upperTriangular (fun i j hij => hU1 i j hij), hU2]
  simp [hL2]

lemma keysN4_props {n x : ℕ} {irr : List ℕ} (hn : n ≤ 15) (hirr : IrrOK n irr)
    (hx : x ∈ keysN4 irr n) :
    (x / 16) / 512 < 512 ∧ (pcode x).1 ||| (pcode x).2 ≠ 0 := by
  simp only [keysN4, List.mem_flatMap, List.mem_map, List.mem_range'_1] at hx
  obtain ⟨m, hm, e, ⟨he1, he2⟩, rfl⟩ := hx
  have h16 : (m * 16 + e) / 16 = m := by omega
  have hlt := hirr.lt m hm
  refine ⟨by rw [h16]; omega, ?_⟩
  simp only [pcode, h16]
  exact hirr.ne m hm

lemma sum_ofFn_len {r n : ℕ} (key : Fin r → ℕ) (h : ∑ j, wt4 (key j) = n) :
    ∑ j : Fin (List.ofFn key).length, wt4 ((List.ofFn key).get j) = n := by
  rw [← h]
  refine Finset.sum_equiv (finCongr List.length_ofFn) (by simp) (fun j _ => ?_)
  simp [List.get_ofFn] <;> rfl

lemma NstdL4_ofFn {r n : ℕ} (key : Fin r → ℕ) (h : ∑ j, wt4 (key j) = n) :
    NstdL4 (List.ofFn key) n = Nstd4 key n h := by
  have aux : ∀ (r' : ℕ) (he : r' = r) (key' : Fin r' → ℕ),
      (∀ j, key' j = key (Fin.cast he j)) →
      ∃ h' : ∑ j, wt4 (key' j) = n, Nstd4 key' n h' = Nstd4 key n h := by
    intro r' he key' hk
    subst he
    have : key' = key := funext fun j => by simpa using hk j
    subst this
    exact ⟨h, rfl⟩
  obtain ⟨h', e⟩ := aux _ List.length_ofFn (fun j => (List.ofFn key).get j)
    (fun j => List.get_ofFn _ _)
  unfold NstdL4
  rw [dif_pos h']
  exact e

lemma core_alg {n : ℕ} (U Ui N Pw Pwi Qw Qwi Yw Sm c Ci : Matrix (Fin n) (Fin n) GF4)
    (hUUi : U * Ui = 1) (hc1 : c * Ci = 1) (hcS : c * Sm = Sm * c) (hPwi : Pwi * Pw = 1)
    (hQwi : Qw * Qwi = 1) (hQ : Qw = Pw * Yw) (hN : N * Qw = Pw * (Sm * Yw * Sm)) :
    (Ui * Pw * c) * Sm * (Ci * Pwi * U) * ((Ui * Qw * c) * Sm * (Ci * Qwi * U)) =
      Ui * N * U := by
  have hcSC : c * Sm * Ci = Sm := by rw [hcS, Matrix.mul_assoc, hc1, Matrix.mul_one]
  have hY : Pwi * Qw = Yw := by rw [hQ, ← Matrix.mul_assoc, hPwi, Matrix.one_mul]
  calc (Ui * Pw * c) * Sm * (Ci * Pwi * U) * ((Ui * Qw * c) * Sm * (Ci * Qwi * U))
      = Ui * Pw * (c * Sm * Ci) * Pwi * (U * Ui) * Qw * (c * Sm * Ci) * Qwi * U := by
        simp only [Matrix.mul_assoc]
    _ = Ui * Pw * Sm * (Pwi * Qw) * Sm * Qwi * U := by
        rw [hcSC, hUUi]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Ui * (Pw * (Sm * Yw * Sm)) * Qwi * U := by
        rw [hY]; simp only [Matrix.mul_assoc]
    _ = Ui * (N * Qw) * Qwi * U := by rw [hN]
    _ = Ui * N * U := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Qw Qwi U, hQwi, Matrix.one_mul]

lemma conj_inv_eq {n : ℕ} (M Mi X : Matrix (Fin n) (Fin n) GF4) (h1 : Mi * M = 1)
    (h2 : M * X = 1) : X = Mi := by
  calc X = (Mi * M) * X := by rw [h1, Matrix.one_mul]
    _ = Mi * (M * X) := by rw [Matrix.mul_assoc]
    _ = Mi := by rw [h2, Matrix.mul_one]

/-- Matrix-level witness: `N = P S P⁻¹ · Q S Q⁻¹` with `P, Q ∈ SL`, `Y = P⁻¹ Q`. -/
@[expose] def WitM {n : ℕ} (Sm N : Matrix (Fin n) (Fin n) GF4) : Prop :=
  ∃ Pw Qw Yw : Matrix (Fin n) (Fin n) GF4, Pw.det = 1 ∧ Qw.det = 1 ∧
    N * Qw = Pw * (Sm * Yw * Sm) ∧ Qw = Pw * Yw

/-- The cover theorem for `ε = +1`, given a verified table. -/
theorem cover_generic4M {n : ℕ} (hn : n ≤ 15) {irr : List ℕ} (hirr : IrrOK n irr) (Sm : Matrix (Fin n) (Fin n) GF4)
    (hSdet : Sm.det = 1)
    (hcent : ∀ d : GF4, d ≠ 0 → ∃ c Ci : Matrix (Fin n) (Fin n) GF4, c * Ci = 1 ∧ Ci * c = 1 ∧
      c * Sm = Sm * c ∧ c.det = d)
    (hsound : ∀ L ∈ gen4 irr n, detKey L = 1 →
      (∑ j : Fin L.length, wt4 (L.get j) = n) → WitM Sm (NstdL4 L n))
    (A : Matrix.SpecialLinearGroup (Fin n) GF4) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin n) GF4,
      A = P * ⟨Sm, hSdet⟩ * P⁻¹ * (Q * ⟨Sm, hSdet⟩ * Q⁻¹) := by
  obtain ⟨r, key, Pm, Pmi, hPP, hPP', hmono, hkeys, h, ρ, hρ⟩ := rcf_keys4 hn hirr _ (by rw [A.2]; exact one_ne_zero)
  obtain ⟨Pr, Pri, hr1, hr2, hr3⟩ := perm_conj ρ (Nstd4 key n h)
  have hL : List.ofFn key ∈ gen4 irr n := by
    have hw : ∀ j, wt4 (key j) = wtc (key j) := fun j => by
      obtain ⟨hp1, hp2⟩ := keysN4_props hn hirr (hkeys j).1
      exact wt4_eq_wtc _ hp1 hp2
    apply gen4_complete
    · exact List.pairwise_ofFn.mpr (fun i j hij => hmono hij.le)
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨(hkeys j).1, by rw [← hw j]; exact (hkeys j).2⟩
    · rw [List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp, ← hw]
      exact h
  have hdN : (Nstd4 key n h).det = 1 := by
    have e1 : (Pm * (A : Matrix (Fin n) (Fin n) GF4) * Pmi).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, A.2, mul_one, ← Matrix.det_mul, hPP, Matrix.det_one]
    rw [hρ] at e1
    rwa [Matrix.det_submatrix_equiv_self ρ] at e1
  have hdK : detKey (List.ofFn key) = 1 := by
    unfold detKey
    rw [List.map_ofFn, List.prod_ofFn]
    rw [det_Nstd4 key h (fun j => (hkeys j).2)] at hdN
    rw [← hdN]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (detc_eq _ (keysN4_props hn hirr (hkeys j).1).1).symm
  obtain ⟨Pw, Qw, Yw, hdP, hdQ, hw1, hw2⟩ := hsound _ hL hdK (sum_ofFn_len key h)
  rw [NstdL4_ofFn key h] at hw1
  set N := Nstd4 key n h with hNdef
  set U := Pri * Pm with hU
  set Ui := Pmi * Pr with hUi
  have hUUi : U * Ui = 1 := by
    calc U * Ui = Pri * (Pm * Pmi) * Pr := by simp only [hU, hUi, Matrix.mul_assoc]
      _ = 1 := by rw [hPP, Matrix.mul_one, hr2]
  have hUiU : Ui * U = 1 := by
    calc Ui * U = Pmi * (Pr * Pri) * Pm := by simp only [hU, hUi, Matrix.mul_assoc]
      _ = 1 := by rw [hr1, Matrix.mul_one, hPP']
  have hAeq : (A : Matrix (Fin n) (Fin n) GF4) = Ui * N * U := by
    have h1 : Pm * (A : Matrix (Fin n) (Fin n) GF4) * Pmi = Pr * N * Pri := by
      rw [hρ, hr3]
    calc (A : Matrix (Fin n) (Fin n) GF4) = Pmi * (Pm * A * Pmi) * Pm := by
          calc (A : Matrix (Fin n) (Fin n) GF4) = (Pmi * Pm) * A * (Pmi * Pm) := by
                rw [hPP', Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = Ui * N * U := by rw [h1]; simp only [hU, hUi, Matrix.mul_assoc]
  -- the determinant of `U` and the centralizing element
  have hdUi : Ui.det * U.det = 1 := by rw [← Matrix.det_mul, hUiU, Matrix.det_one]
  have hd0 : U.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdUi; exact zero_ne_one hdUi
  obtain ⟨c, Ci, hc1, hc2, hcS, hcd⟩ := hcent U.det hd0
  set Pwi := Matrix.adjugate Pw with hPwi
  set Qwi := Matrix.adjugate Qw with hQwi
  have hPwi1 : Pw * Pwi = 1 := by rw [hPwi, Matrix.mul_adjugate, hdP, one_smul]
  have hPwi2 : Pwi * Pw = 1 := by rw [hPwi, Matrix.adjugate_mul, hdP, one_smul]
  have hQwi1 : Qw * Qwi = 1 := by rw [hQwi, Matrix.mul_adjugate, hdQ, one_smul]
  have hQwi2 : Qwi * Qw = 1 := by rw [hQwi, Matrix.adjugate_mul, hdQ, one_smul]
  have hdetP : (Ui * Pw * c).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hdP, hcd, mul_one]
    exact hdUi
  have hdetQ : (Ui * Qw * c).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, hdQ, hcd, mul_one]
    exact hdUi
  let p : Matrix.SpecialLinearGroup (Fin n) GF4 := ⟨Ui * Pw * c, hdetP⟩
  let q : Matrix.SpecialLinearGroup (Fin n) GF4 := ⟨Ui * Qw * c, hdetQ⟩
  refine ⟨p, q, ?_⟩
  have hpi : ((p⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF4) : Matrix (Fin n) (Fin n) GF4) =
      Ci * Pwi * U := by
    have hmul : (Ui * Pw * c) * ((p⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF4) :
        Matrix (Fin n) (Fin n) GF4) = 1 := by
      have h0 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin n) GF4 =>
        (g : Matrix (Fin n) (Fin n) GF4)) (mul_inv_cancel p)
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h0
      exact h0
    refine conj_inv_eq _ _ _ ?_ hmul
    calc Ci * Pwi * U * (Ui * Pw * c) = Ci * (Pwi * (U * Ui) * Pw) * c := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUUi, Matrix.mul_one, hPwi2, Matrix.mul_one, hc2]
  have hqi : ((q⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF4) : Matrix (Fin n) (Fin n) GF4) =
      Ci * Qwi * U := by
    have hmul : (Ui * Qw * c) * ((q⁻¹ : Matrix.SpecialLinearGroup (Fin n) GF4) :
        Matrix (Fin n) (Fin n) GF4) = 1 := by
      have h0 := congrArg (fun g : Matrix.SpecialLinearGroup (Fin n) GF4 =>
        (g : Matrix (Fin n) (Fin n) GF4)) (mul_inv_cancel q)
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h0
      exact h0
    refine conj_inv_eq _ _ _ ?_ hmul
    calc Ci * Qwi * U * (Ui * Qw * c) = Ci * (Qwi * (U * Ui) * Qw) * c := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUUi, Matrix.mul_one, hQwi2, Matrix.mul_one, hc2]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  rw [hpi, hqi]
  show (A : Matrix (Fin n) (Fin n) GF4) = (Ui * Pw * c) * Sm * (Ci * Pwi * U) *
    ((Ui * Qw * c) * Sm * (Ci * Qwi * U))
  rw [core_alg U Ui N Pw Pwi Qw Qwi Yw Sm c Ci hUUi hc1 hcS hPwi2 hQwi1 hw2 hw1, hAeq]


/-- The cover theorem for the unpacked tables. -/
theorem cover_generic4 {n : ℕ} (hn : n ≤ 15) {irr : List ℕ} (hirr : IrrOK n irr) (S : List ℕ)
    (hSdet : (bitMat4 n S).det = 1)
    (hcent : ∀ d : GF4, d ≠ 0 → ∃ c Ci : Matrix (Fin n) (Fin n) GF4, c * Ci = 1 ∧ Ci * c = 1 ∧
      c * bitMat4 n S = bitMat4 n S * c ∧ c.det = d)
    (hsound : ∀ L ∈ gen4 irr n, detKey L = 1 → ∃ w : Wit4, WitOK4 n S L w)
    (A : Matrix.SpecialLinearGroup (Fin n) GF4) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin n) GF4,
      A = P * ⟨bitMat4 n S, hSdet⟩ * P⁻¹ * (Q * ⟨bitMat4 n S, hSdet⟩ * Q⁻¹) :=
  cover_generic4M hn hirr _ hSdet hcent (fun L hL hd _ => by
    obtain ⟨w, hw1, hw2, hLp, hUp, hLq, hUq⟩ := hsound L hL hd
    exact ⟨_, _, bitMat4 n w.Y, det_LU hLp hUp, det_LU hLq hUq, hw1, hw2⟩) A

end CFSG.LeanEval.Ore.ExcResidue
