module

public import LeanEval.Ore.Lie.PSL.Cyclic
public import LeanEval.Ore.Lie.PSL.SmallField.RegTop
public import Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LeanEval.Ore

/-- Target factorisation (to be proved): over `F₂`, `n ≥ 3`, every element of `SL_n` is a product
`B * C⁻¹` of two regular unipotent matrices. (Checked numerically: n = 3, 4 exhaustively.) -/
theorem regunip_factor_F2 (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Fintype K]
    (hK : Fintype.card K = 2) (g : Matrix.SpecialLinearGroup (Fin n) K) :
    ∃ B C : Matrix.SpecialLinearGroup (Fin n) K,
      IsRegUnip (B : Matrix (Fin n) (Fin n) K) ∧ IsRegUnip (C : Matrix (Fin n) (Fin n) K) ∧
        g = B * C⁻¹ := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  have hdet : IsUnit (g : Matrix (Fin (j + 3)) (Fin (j + 3)) K).det := by
    rw [g.2]; exact isUnit_one
  obtain ⟨B, E, hB, hE, hgBE⟩ := F2.regunip_matrix hK j _ hdet
  have dB : B.det = 1 := F2.det_one_of_isUnit hK B (F2.isUnit_det_of_regUnip hB)
  have dE : E.det = 1 := F2.det_one_of_isUnit hK E (F2.isUnit_det_of_regUnip hE)
  let Bs : Matrix.SpecialLinearGroup (Fin (j + 3)) K := ⟨B, dB⟩
  let Es : Matrix.SpecialLinearGroup (Fin (j + 3)) K := ⟨E, dE⟩
  refine ⟨Bs, Es⁻¹, hB, ?_, ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_inv]
    have h1 : E * E.adjugate = 1 := by rw [Matrix.mul_adjugate, dE, one_smul]
    have h2 : E.adjugate * E = 1 := by rw [Matrix.adjugate_mul, dE, one_smul]
    exact F2.isRegUnip_inv h1 h2 hE
  · rw [inv_inv]
    exact Subtype.ext hgBE

theorem thompson_SL_F2 (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Fintype K]
    (hK : Fintype.card K = 2) (g : Matrix.SpecialLinearGroup (Fin n) K) :
    ∃ x y : Matrix.SpecialLinearGroup (Fin n) K, g = x * y * x⁻¹ * y⁻¹ := by
  classical
  obtain ⟨B, C, hB, hC, rfl⟩ := regunip_factor_F2 n hn K hK g
  obtain ⟨T, hT, hTC⟩ := regUnip_conj hC hB
  have hdet : T.det = 1 := by
    have hsub : Subsingleton Kˣ :=
      Fintype.card_le_one_iff_subsingleton.1 (by rw [Fintype.card_units, hK])
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det T).1 hT
    rw [← hu, Subsingleton.elim u 1]; rfl
  let S : Matrix.SpecialLinearGroup (Fin n) K := ⟨T, hdet⟩
  refine ⟨S, C, ?_⟩
  have h : S * C = B * S := Subtype.ext hTC
  have : B = S * C * S⁻¹ := by rw [h]; group
  rw [this]

end CFSG.LeanEval.Ore
