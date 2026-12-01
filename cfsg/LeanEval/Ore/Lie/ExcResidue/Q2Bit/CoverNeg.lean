module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC

/-!
# `cover_generic` with the sign fixed to `-1` (all witnesses have `pos = false`)
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.MatCover

namespace CFSG.LeanEval.Ore.ExcResidue

/-- The cover theorem, given a verified table. -/
theorem cover_generic_neg {n : ℕ} (hn : n ≤ 8) (S Si : List ℕ)
    (hS : bitMat n S * bitMat n Si = 1) (hSi : bitMat n Si * bitMat n S = 1)
    (hsound : ∀ L ∈ gen irrBits n, ∃ w : Wit, w.pos = false ∧ WitOK n S Si L w)
    (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin n) (ZMod 2),
      A = P * slOfInv _ _ hS hSi * P⁻¹ * (Q * (slOfInv _ _ hS hSi) ^ (-1 : ℤ) * Q⁻¹) := by
  have hdet : IsUnit (A : Matrix (Fin n) (Fin n) (ZMod 2)).det := by
    rw [A.2]; exact isUnit_one
  obtain ⟨r, key, Pm, Pmi, hPP, hPP', hmono, hkeys, h, ρ, hρ⟩ := rcf_keys hn _ hdet
  obtain ⟨Pr, Pri, hr1, hr2, hr3⟩ := perm_conj ρ (Nstd key n h)
  have hL : List.ofFn key ∈ gen irrBits n := by
    apply gen_complete
    · exact List.pairwise_ofFn.mpr (fun i j hij => hmono hij.le)
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact hkeys j
    · rw [List.map_ofFn, List.sum_ofFn]; exact h
  obtain ⟨w, hpos, hw, hP1, hP2, hQ1, hQ2⟩ := hsound _ hL
  rw [NstdL_ofFn key h] at hw
  set N := Nstd key n h with hNdef
  set Pw := bitMat n w.P
  set Piw := bitMat n w.Pi
  set Qw := bitMat n w.Q
  set Qiw := bitMat n w.Qi
  set Sm := bitMat n S
  set Sim := bitMat n Si
  set U := Pri * Pm with hU
  set Ui := Pmi * Pr with hUi
  have hUUi : U * Ui = 1 := by
    calc U * Ui = Pri * (Pm * Pmi) * Pr := by simp only [hU, hUi, Matrix.mul_assoc]
      _ = 1 := by rw [hPP, Matrix.mul_one, hr2]
  have hUiU : Ui * U = 1 := by
    calc Ui * U = Pmi * (Pr * Pri) * Pm := by simp only [hU, hUi, Matrix.mul_assoc]
      _ = 1 := by rw [hr1, Matrix.mul_one, hPP']
  have hAeq : (A : Matrix (Fin n) (Fin n) (ZMod 2)) = Ui * N * U := by
    have h1 : Pm * (A : Matrix (Fin n) (Fin n) (ZMod 2)) * Pmi = Pr * N * Pri := by
      rw [hρ, hr3]
    calc (A : Matrix (Fin n) (Fin n) (ZMod 2)) = Pmi * (Pm * A * Pmi) * Pm := by
          calc (A : Matrix (Fin n) (Fin n) (ZMod 2)) = (Pmi * Pm) * A * (Pmi * Pm) := by
                rw [hPP', Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = Ui * N * U := by rw [h1]; simp only [hU, hUi, Matrix.mul_assoc]
  have hp1 : Ui * Pw * (Piw * U) = 1 := by
    calc Ui * Pw * (Piw * U) = Ui * (Pw * Piw) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP1, Matrix.mul_one, hUiU]
  have hp2 : Piw * U * (Ui * Pw) = 1 := by
    calc Piw * U * (Ui * Pw) = Piw * (U * Ui) * Pw := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUUi, Matrix.mul_one, hP2]
  have hq1 : Ui * Qw * (Qiw * U) = 1 := by
    calc Ui * Qw * (Qiw * U) = Ui * (Qw * Qiw) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ1, Matrix.mul_one, hUiU]
  have hq2 : Qiw * U * (Ui * Qw) = 1 := by
    calc Qiw * U * (Ui * Qw) = Qiw * (U * Ui) * Qw := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUUi, Matrix.mul_one, hQ2]
  have key : ∀ Se : Matrix (Fin n) (Fin n) (ZMod 2),
      (Ui * Pw) * Sm * (Piw * U) * ((Ui * Qw) * Se * (Qiw * U)) =
        Ui * (Pw * Sm * Piw * (Qw * Se * Qiw)) * U := by
    intro Se
    have e1 : (Ui * Pw) * Sm * (Piw * U) = Ui * (Pw * Sm * Piw) * U := by simp only [Matrix.mul_assoc]
    have e2 : (Ui * Qw) * Se * (Qiw * U) = Ui * (Qw * Se * Qiw) * U := by simp only [Matrix.mul_assoc]
    rw [e1, e2, conj_mul U Ui _ _ hUUi]
  refine ⟨slOfInv _ _ hp1 hp2, slOfInv _ _ hq1 hq2, ?_⟩
  apply Subtype.ext
  simp only [hpos, Bool.false_eq_true, if_false] at hw
  simp only [Matrix.SpecialLinearGroup.coe_mul, slOfInv_inv, zpow_neg_one, slOfInv_coe]
  rw [key Sim, ← hw, hAeq]

end CFSG.LeanEval.Ore.ExcResidue
