module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverB3
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Table3
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Glue over `ZMod 3`: the cover theorem from a verified table
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL

namespace CFSG.LeanEval.Ore.ExcResidue.F3

/-- An invertible matrix of determinant `1` as an element of `SL`. -/
@[expose] def slOfInv3 {n : ℕ} (M Mi : Matrix (Fin n) (Fin n) (ZMod 3)) (_h1 : M * Mi = 1)
    (_h2 : Mi * M = 1) (hd : M.det = 1) : Matrix.SpecialLinearGroup (Fin n) (ZMod 3) :=
  ⟨M, hd⟩

lemma slOfInv3_coe {n : ℕ} (M Mi : Matrix (Fin n) (Fin n) (ZMod 3)) (h1 : M * Mi = 1)
    (h2 : Mi * M = 1) (hd : M.det = 1) :
    (slOfInv3 M Mi h1 h2 hd : Matrix (Fin n) (Fin n) (ZMod 3)) = M := rfl

lemma slOfInv3_inv {n : ℕ} (M Mi : Matrix (Fin n) (Fin n) (ZMod 3)) (h1 : M * Mi = 1)
    (h2 : Mi * M = 1) (hd : M.det = 1) (hd' : Mi.det = 1) :
    (slOfInv3 M Mi h1 h2 hd)⁻¹ = slOfInv3 Mi M h2 h1 hd' := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  exact h1

lemma det_inv_of_mul {n : ℕ} (M Mi : Matrix (Fin n) (Fin n) (ZMod 3)) (h1 : M * Mi = 1)
    (hd : M.det = 1) : Mi.det = 1 := by
  have : M.det * Mi.det = 1 := by rw [← Matrix.det_mul, h1]; simp
  rw [hd, one_mul] at this; exact this

lemma NstdL3_ofFn {r n : ℕ} (key : Fin r → ℕ) (h : ∑ j, wt (key j) = n) :
    NstdL3 (List.ofFn key) n = Nstd3 key n h := by
  have aux : ∀ (r' : ℕ) (he : r' = r) (key' : Fin r' → ℕ),
      (∀ j, key' j = key (Fin.cast he j)) →
      ∃ h' : ∑ j, wt (key' j) = n, Nstd3 key' n h' = Nstd3 key n h := by
    intro r' he key' hk
    subst he
    have : key' = key := funext fun j => by simpa using hk j
    subst this
    exact ⟨h, rfl⟩
  obtain ⟨h', e⟩ := aux _ List.length_ofFn (fun j => (List.ofFn key).get j)
    (fun j => List.get_ofFn _ _)
  unfold NstdL3
  rw [dif_pos h']
  exact e

lemma conj_mul3 {n : ℕ} (U Ui X Y : Matrix (Fin n) (Fin n) (ZMod 3)) (h : U * Ui = 1) :
    (Ui * X * U) * (Ui * Y * U) = Ui * (X * Y) * U := by
  calc (Ui * X * U) * (Ui * Y * U) = Ui * X * (U * Ui) * Y * U := by simp only [Matrix.mul_assoc]
    _ = Ui * (X * Y) * U := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma adj_eq {n : ℕ} (U Ui Pw Piw Zm Zmi Ze : Matrix (Fin n) (Fin n) (ZMod 3))
    (hZ1 : Zm * Zmi = 1) (hc : Zm * Ze = Ze * Zm) :
    (Ui * Pw * Zm) * Ze * (Zmi * Piw * U) = Ui * (Pw * Ze * Piw) * U := by
  calc (Ui * Pw * Zm) * Ze * (Zmi * Piw * U) = Ui * Pw * (Zm * Ze * Zmi) * Piw * U := by
        simp only [Matrix.mul_assoc]
    _ = Ui * (Pw * Ze * Piw) * U := by
        rw [hc, Matrix.mul_assoc Ze Zm Zmi, hZ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]


lemma gen_det {Bk : List (List ℕ)} {n : ℕ} {L : List ℕ} (h : L ∈ gen Bk n) :
    (L.map dK).prod = 1 := by
  unfold gen at h
  simpa using (List.mem_filter.mp h).2

lemma neg_one_submatrix {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    (-1 : Matrix (Fin n) (Fin n) (ZMod 3)).submatrix ρ ρ = -1 := by
  ext i j
  simp [Matrix.one_apply, ρ.injective.eq_iff]

/-- The cover theorem, given a verified table. -/
theorem cover_generic3 {n : ℕ} (hn : n ≤ 8) (S Si : List (List ℕ)) (Bk : List (List ℕ))
    (special : List ℕ)
    (hS : m3Mat n S * m3Mat n Si = 1) (hSi : m3Mat n Si * m3Mat n S = 1)
    (hSd : (m3Mat n S).det = 1)
    (hbk : ∀ x ∈ keysN irrBits3 n, 0 < wt x → wt x ≤ 8 → x ∈ Bk.getD (wt x - 1) [])
    (hsound : ∀ L ∈ gen Bk n, L = special ∨ ∃ w : Wit3, WitOK3 n S Si L w)
    (hsp : (special.map dK).prod ≠ 1)
    (Zm Zmi : Matrix (Fin n) (Fin n) (ZMod 3)) (hZ1 : Zm * Zmi = 1) (hZ2 : Zmi * Zm = 1)
    (hZd : Zm.det = 2) (hZS : Zm * m3Mat n S = m3Mat n S * Zm)
    (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 3)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin n) (ZMod 3), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * slOfInv3 _ _ hS hSi hSd * P⁻¹ *
        (Q * (slOfInv3 _ _ hS hSi hSd) ^ ε * Q⁻¹) := by
  obtain ⟨r, key, Pm, Pmi, hPP, hPP', hmono, hkeys, hdprod, h, ρ, hρ⟩ := rcf_keys3 hn _ A.2
  obtain ⟨Pr, Pri, hr1, hr2, hr3⟩ := perm_conj ρ (Nstd3 key n h)
  have hL : List.ofFn key ∈ gen Bk n := by
    apply gen_complete
    · exact List.pairwise_ofFn.mpr (fun i j hij => hmono hij.le)
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨hbk _ (hkeys j).1 (hkeys j).2.1 (hkeys j).2.2, (hkeys j).2.1, (hkeys j).2.2⟩
    · rw [List.map_ofFn, List.sum_ofFn]; exact h
    · rw [List.map_ofFn, List.prod_ofFn]; exact hdprod
  have hAeq0 : (A : Matrix (Fin n) (Fin n) (ZMod 3)) =
      (Pmi * Pr) * Nstd3 key n h * (Pri * Pm) := by
    have h1 : Pm * (A : Matrix (Fin n) (Fin n) (ZMod 3)) * Pmi = Pr * Nstd3 key n h * Pri := by
      rw [hρ, hr3]
    calc (A : Matrix (Fin n) (Fin n) (ZMod 3)) = Pmi * (Pm * A * Pmi) * Pm := by
          calc (A : Matrix (Fin n) (Fin n) (ZMod 3)) = (Pmi * Pm) * A * (Pmi * Pm) := by
                rw [hPP', Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc]
  rcases hsound _ hL with hspec | ⟨w, hw⟩
  · exfalso
    have hprod := gen_det hL
    rw [hspec] at hprod
    exact hsp hprod
  · obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hw
    rw [NstdL3_ofFn key h] at hw1
    set N := Nstd3 key n h with hNdef
    set Pw := ldu3 n w.Lp w.Dp w.Up
    set Piw := m3Mat n w.Pi
    set Qw := ldu3 n w.Lq w.Dq w.Uq
    set Qiw := m3Mat n w.Qi
    set Sm := m3Mat n S
    set Smi := m3Mat n Si
    set U := Pri * Pm with hU
    set Ui := Pmi * Pr with hUi
    have hUUi : U * Ui = 1 := by
      calc U * Ui = Pri * (Pm * Pmi) * Pr := by simp only [hU, hUi, Matrix.mul_assoc]
        _ = 1 := by rw [hPP, Matrix.mul_one, hr2]
    have hUiU : Ui * U = 1 := by
      calc Ui * U = Pmi * (Pr * Pri) * Pm := by simp only [hU, hUi, Matrix.mul_assoc]
        _ = 1 := by rw [hr1, Matrix.mul_one, hPP']
    have hAeq : (A : Matrix (Fin n) (Fin n) (ZMod 3)) = Ui * N * U := hAeq0
    have hPiw2 : Piw * Pw = 1 := mul_eq_one_comm.mp hw2
    have hQiw2 : Qiw * Qw = 1 := mul_eq_one_comm.mp hw3
    -- adjust by a centraliser element of determinant `-1` if `det Ui = -1`
    have hdUi : Ui.det * U.det = 1 := by rw [← Matrix.det_mul, hUiU]; simp
    have hexZ : ∃ Zc Zci : Matrix (Fin n) (Fin n) (ZMod 3), Zc * Zci = 1 ∧ Zci * Zc = 1 ∧
        Zc * Sm = Sm * Zc ∧ Ui.det * Zc.det = 1 := by
      have key : ∀ x y : ZMod 3, x * y = 1 → x = 1 ∨ x = 2 := by decide
      rcases key _ _ hdUi with h1 | h2
      · exact ⟨1, 1, by simp, by simp, by simp, by rw [h1]; simp⟩
      · exact ⟨Zm, Zmi, hZ1, hZ2, hZS, by rw [h2, hZd]; decide⟩
    obtain ⟨Zc, Zci, hc1, hc2, hcS, hcd⟩ := hexZ
    have hcSi : Zc * Smi = Smi * Zc := by
      calc Zc * Smi = Smi * Sm * Zc * Smi := by rw [hSi, Matrix.one_mul]
        _ = Smi * (Sm * Zc) * Smi := by simp only [Matrix.mul_assoc]
        _ = Smi * (Zc * Sm) * Smi := by rw [hcS]
        _ = Smi * Zc * (Sm * Smi) := by simp only [Matrix.mul_assoc]
        _ = Smi * Zc := by rw [hS, Matrix.mul_one]
    have hp1 : Ui * Pw * Zc * (Zci * Piw * U) = 1 := by
      calc Ui * Pw * Zc * (Zci * Piw * U) = Ui * (Pw * (Zc * Zci) * Piw) * U := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hc1, Matrix.mul_one, hw2, Matrix.mul_one, hUiU]
    have hp2 : Zci * Piw * U * (Ui * Pw * Zc) = 1 := by
      calc Zci * Piw * U * (Ui * Pw * Zc) = Zci * (Piw * (U * Ui) * Pw) * Zc := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUi, Matrix.mul_one, hPiw2, Matrix.mul_one, hc2]
    have hq1 : Ui * Qw * Zc * (Zci * Qiw * U) = 1 := by
      calc Ui * Qw * Zc * (Zci * Qiw * U) = Ui * (Qw * (Zc * Zci) * Qiw) * U := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hc1, Matrix.mul_one, hw3, Matrix.mul_one, hUiU]
    have hq2 : Zci * Qiw * U * (Ui * Qw * Zc) = 1 := by
      calc Zci * Qiw * U * (Ui * Qw * Zc) = Zci * (Qiw * (U * Ui) * Qw) * Zc := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUi, Matrix.mul_one, hQiw2, Matrix.mul_one, hc2]
    have hpd : (Ui * Pw * Zc).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, hw4, mul_one, hcd]
    have hqd : (Ui * Qw * Zc).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, hw5, mul_one, hcd]
    have hpd' := det_inv_of_mul _ _ hp1 hpd
    have hqd' := det_inv_of_mul _ _ hq1 hqd
    have hSd' : Smi.det = 1 := det_inv_of_mul _ _ hS hSd
    refine ⟨slOfInv3 _ _ hp1 hp2 hpd, slOfInv3 _ _ hq1 hq2 hqd, if w.pos then 1 else -1, ?_, ?_⟩
    · split_ifs <;> simp
    · apply Subtype.ext
      cases hpos : w.pos
      · simp only [hpos, Bool.false_eq_true, if_false] at hw1 ⊢
        rw [slOfInv3_inv _ _ hp1 hp2 hpd hpd', slOfInv3_inv _ _ hq1 hq2 hqd hqd',
          zpow_neg_one, slOfInv3_inv _ _ hS hSi hSd hSd']
        simp only [Matrix.SpecialLinearGroup.coe_mul, slOfInv3_coe]
        rw [adj_eq U Ui Pw Piw Zc Zci Sm hc1 hcS, adj_eq U Ui Qw Qiw Zc Zci Smi hc1 hcSi,
          conj_mul3 U Ui _ _ hUUi, ← hw1, hAeq]
      · simp only [hpos, if_true] at hw1 ⊢
        rw [slOfInv3_inv _ _ hp1 hp2 hpd hpd', slOfInv3_inv _ _ hq1 hq2 hqd hqd', zpow_one]
        simp only [Matrix.SpecialLinearGroup.coe_mul, slOfInv3_coe]
        rw [adj_eq U Ui Pw Piw Zc Zci Sm hc1 hcS, adj_eq U Ui Qw Qiw Zc Zci Sm hc1 hcS,
          conj_mul3 U Ui _ _ hUUi, ← hw1, hAeq]

end CFSG.LeanEval.Ore.ExcResidue.F3
