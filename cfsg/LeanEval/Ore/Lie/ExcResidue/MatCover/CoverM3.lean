module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC3

/-!
# Matrix-level cover over `ZMod 3` for an arbitrary invertible `S` and the pair `(S, S⁻¹)`

For `S ∈ GL_n(3)` (of any determinant) this gives conjugators `P, Q ∈ SL_n(3)` with
`A = P S P⁻¹ · Q S⁻¹ Q⁻¹`, for the elements `A` of the table (all det-1 classes except the
excluded `-1` class).
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL

namespace CFSG.LeanEval.Ore.ExcResidue.F3

/-- Chunks with all signs negative. -/
@[expose] def chunkOK3neg (n : ℕ) (S Si : List (List ℕ)) (W : List (List ℕ × Wit3)) : Bool :=
  chunkOK3 n S Si W && W.all fun e => decide (e.2.pos = false)

lemma chunkOK3neg_sound {n : ℕ} {S Si : List (List ℕ)} {W : List (List ℕ × Wit3)}
    (h : chunkOK3neg n S Si W = true) {L : List ℕ} {w : Wit3} (hm : (L, w) ∈ W) :
    WitOK3 n S Si L w ∧ w.pos = false := by
  simp only [chunkOK3neg, Bool.and_eq_true] at h
  refine ⟨chunkOK3_sound h.1 hm, ?_⟩
  have := List.all_eq_true.mp h.2 _ hm
  simpa using this

theorem cover_matrix3_neg {n : ℕ} (hn : n ≤ 8) (S Si : List (List ℕ)) (Bk : List (List ℕ))
    (special : List ℕ)
    (hS : m3Mat n S * m3Mat n Si = 1) (hSi : m3Mat n Si * m3Mat n S = 1)
    (hbk : ∀ x ∈ keysN irrBits3 n, 0 < wt x → wt x ≤ 8 → x ∈ Bk.getD (wt x - 1) [])
    (hsound : ∀ L ∈ gen Bk n, L = special ∨ ∃ w : Wit3, WitOK3 n S Si L w ∧ w.pos = false)
    (hsp : (special.map dK).prod ≠ 1 ∨ NstdL3 special n = -1)
    (Zm Zmi : Matrix (Fin n) (Fin n) (ZMod 3)) (hZ1 : Zm * Zmi = 1) (hZ2 : Zmi * Zm = 1)
    (hZd : Zm.det = 2) (hZS : Zm * m3Mat n S = m3Mat n S * Zm)
    (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 3))
    (hA : (A : Matrix (Fin n) (Fin n) (ZMod 3)) ≠ -1) :
    ∃ P Pi Q Qi : Matrix (Fin n) (Fin n) (ZMod 3), P * Pi = 1 ∧ Pi * P = 1 ∧ Q * Qi = 1 ∧
      Qi * Q = 1 ∧ P.det = 1 ∧ Q.det = 1 ∧
      (A : Matrix (Fin n) (Fin n) (ZMod 3)) = P * m3Mat n S * Pi * (Q * m3Mat n Si * Qi) := by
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
  rcases hsound _ hL with hspec | ⟨w, hw, hpos⟩
  · exfalso
    have hprod := gen_det hL
    rw [hspec] at hprod
    rcases hsp with hne | hneg
    · exact hne hprod
    · rw [← hspec, NstdL3_ofFn key h] at hneg
      apply hA
      rw [hAeq0, hneg]
      calc (Pmi * Pr) * (-1 : Matrix (Fin n) (Fin n) (ZMod 3)) * (Pri * Pm)
          = -((Pmi * Pr) * (Pri * Pm)) := by simp [Matrix.mul_neg, Matrix.neg_mul]
        _ = -1 := by
          have : (Pmi * Pr) * (Pri * Pm) = 1 := by
            calc (Pmi * Pr) * (Pri * Pm) = Pmi * (Pr * Pri) * Pm := by simp only [Matrix.mul_assoc]
              _ = 1 := by rw [hr1, Matrix.mul_one, hPP']
          rw [this]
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
    refine ⟨Ui * Pw * Zc, Zci * Piw * U, Ui * Qw * Zc, Zci * Qiw * U, hp1, hp2, hq1, hq2, hpd, hqd, ?_⟩
    simp only [hpos, Bool.false_eq_true, if_false] at hw1
    rw [adj_eq U Ui Pw Piw Zc Zci Sm hc1 hcS, adj_eq U Ui Qw Qiw Zc Zci Smi hc1 hcSi,
      conj_mul3 U Ui _ _ hUUi, ← hw1, hAeq]

end CFSG.LeanEval.Ore.ExcResidue.F3
