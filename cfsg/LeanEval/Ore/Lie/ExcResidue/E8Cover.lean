module

public import LeanEval.Ore.Lie.ExcResidue.E8Bridge
public import LeanEval.Ore.Lie.ExcResidue.MatCover.Cover8GF4PCore

/-!
# E8(4): the SL₈(4) cover for the type-32 element `S`, and the final certificate

`cov1_E8` is `e8_cover_core` (fac0e429, `MatCover/Cover8GF4PCore`) transported along
`twProdC GF4 7 wordS = bitMat4 8 S8rows` (`E8Bridge`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E8Data

theorem wordS_eq : twProdC GF4 7 wordS = ⟨bitMat4 8 S8rows, S8_det⟩ :=
  Subtype.ext wordS_matrix

theorem cov1_E8 : ∀ A : Matrix.SpecialLinearGroup (Fin (7 + 1)) GF4,
    ∃ P Q : Matrix.SpecialLinearGroup (Fin (7 + 1)) GF4,
      A = P * twProdC GF4 7 wordS * P⁻¹ * (Q * twProdC GF4 7 wordS ^ (1 : ℤ) * Q⁻¹) := by
  intro A
  obtain ⟨P, Q, h⟩ := e8_cover_core A
  refine ⟨P, Q, ?_⟩
  rw [zpow_one, wordS_eq]
  exact h

def e8CertFinal : E8Cert := e8Cert cov1_E8

end CFSG.LeanEval.Ore.ExcResidue.E8Data
