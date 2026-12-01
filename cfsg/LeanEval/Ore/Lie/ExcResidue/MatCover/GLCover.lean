module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC4
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Cover of `SL_n(4)` by `GL_n(4)`-conjugates of `S` and `S⁻¹` (non-central elements)

Same method as `CoverC4`, but the conjugators are only required to lie in `GL_n`, so no
determinant adjustment is needed.  Scalar classes are excluded by the hypothesis `hnc`.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Matrix-level witness for `N = P S P⁻¹ · Q S⁻¹ Q⁻¹` with `P, Q` invertible. -/
@[expose] def WitG {n : ℕ} (Sm Si N : Matrix (Fin n) (Fin n) GF4) : Prop :=
  ∃ P Pi Q Qi Y : Matrix (Fin n) (Fin n) GF4, P * Pi = 1 ∧ Q * Qi = 1 ∧ Q = P * Y ∧
    N * Q = P * (Sm * Y * Si)

lemma core_alg2 {n : ℕ} (U Ui N Pw Pwi Qw Qwi Yw Sm Si : Matrix (Fin n) (Fin n) GF4)
    (hUUi : U * Ui = 1) (hPwi : Pwi * Pw = 1) (hQwi : Qw * Qwi = 1) (hQ : Qw = Pw * Yw)
    (hN : N * Qw = Pw * (Sm * Yw * Si)) :
    (Ui * Pw) * Sm * (Pwi * U) * ((Ui * Qw) * Si * (Qwi * U)) = Ui * N * U := by
  have hY : Pwi * Qw = Yw := by rw [hQ, ← Matrix.mul_assoc, hPwi, Matrix.one_mul]
  calc (Ui * Pw) * Sm * (Pwi * U) * ((Ui * Qw) * Si * (Qwi * U))
      = Ui * Pw * Sm * (Pwi * (U * Ui) * Qw) * Si * Qwi * U := by simp only [Matrix.mul_assoc]
    _ = Ui * Pw * Sm * (Pwi * Qw) * Si * Qwi * U := by rw [hUUi, Matrix.mul_one]
    _ = Ui * (Pw * (Sm * Yw * Si)) * Qwi * U := by rw [hY]; simp only [Matrix.mul_assoc]
    _ = Ui * (N * Qw) * Qwi * U := by rw [hN]
    _ = Ui * N * U := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Qw Qwi U, hQwi, Matrix.one_mul]

theorem cover_glM {n : ℕ} (hn : n ≤ 15) {irr : List ℕ} (hirr : IrrOK n irr)
    (Sm Si : Matrix (Fin n) (Fin n) GF4)
    (hsound : ∀ L ∈ gen4 irr n, detKey L = 1 → (∑ j : Fin L.length, wt4 (L.get j) = n) →
      (∃ c : GF4, NstdL4 L n = c • 1) ∨ WitG Sm Si (NstdL4 L n))
    (A : Matrix.SpecialLinearGroup (Fin n) GF4)
    (hnc : ∀ c : GF4, (A : Matrix (Fin n) (Fin n) GF4) ≠ c • 1) :
    ∃ P Q : Matrix.GeneralLinearGroup (Fin n) GF4,
      (A : Matrix (Fin n) (Fin n) GF4) =
        (P : Matrix (Fin n) (Fin n) GF4) * Sm * ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) GF4) :
          Matrix (Fin n) (Fin n) GF4) *
        ((Q : Matrix (Fin n) (Fin n) GF4) * Si *
          ((Q⁻¹ : Matrix.GeneralLinearGroup (Fin n) GF4) : Matrix (Fin n) (Fin n) GF4)) := by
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
  rcases hsound _ hL hdK (sum_ofFn_len key h) with ⟨c, hc⟩ | hw
  · exfalso
    rw [NstdL4_ofFn key h] at hc
    have hc' : N = c • 1 := hc
    apply hnc c
    rw [hAeq, hc']
    calc Ui * (c • (1 : Matrix (Fin n) (Fin n) GF4)) * U = c • (Ui * U) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = c • 1 := by rw [hUiU]
  · obtain ⟨Pw, Pwi, Qw, Qwi, Yw, h1, h2, hQ, hN⟩ := hw
    rw [NstdL4_ofFn key h] at hN
    have h1' : Pwi * Pw = 1 := mul_eq_one_comm.mp h1
    have h2' : Qwi * Qw = 1 := mul_eq_one_comm.mp h2
    have hp1 : (Ui * Pw) * (Pwi * U) = 1 := by
      calc (Ui * Pw) * (Pwi * U) = Ui * (Pw * Pwi) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, hUiU]
    have hp2 : (Pwi * U) * (Ui * Pw) = 1 := by
      calc (Pwi * U) * (Ui * Pw) = Pwi * (U * Ui) * Pw := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUi, Matrix.mul_one, h1']
    have hq1 : (Ui * Qw) * (Qwi * U) = 1 := by
      calc (Ui * Qw) * (Qwi * U) = Ui * (Qw * Qwi) * U := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h2, Matrix.mul_one, hUiU]
    have hq2 : (Qwi * U) * (Ui * Qw) = 1 := by
      calc (Qwi * U) * (Ui * Qw) = Qwi * (U * Ui) * Qw := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUi, Matrix.mul_one, h2']
    refine ⟨⟨Ui * Pw, Pwi * U, hp1, hp2⟩, ⟨Ui * Qw, Qwi * U, hq1, hq2⟩, ?_⟩
    have hpi : ((⟨Ui * Pw, Pwi * U, hp1, hp2⟩ : Matrix.GeneralLinearGroup (Fin n) GF4)⁻¹ :
        Matrix.GeneralLinearGroup (Fin n) GF4) = ⟨Pwi * U, Ui * Pw, hp2, hp1⟩ := rfl
    have hqi : ((⟨Ui * Qw, Qwi * U, hq1, hq2⟩ : Matrix.GeneralLinearGroup (Fin n) GF4)⁻¹ :
        Matrix.GeneralLinearGroup (Fin n) GF4) = ⟨Qwi * U, Ui * Qw, hq2, hq1⟩ := rfl
    rw [hpi, hqi]
    show (A : Matrix (Fin n) (Fin n) GF4) = (Ui * Pw) * Sm * (Pwi * U) * ((Ui * Qw) * Si * (Qwi * U))
    rw [core_alg2 U Ui N Pw Pwi Qw Qwi Yw Sm Si hUUi h1' h2 hQ hN, hAeq]

end CFSG.LeanEval.Ore.ExcResidue
