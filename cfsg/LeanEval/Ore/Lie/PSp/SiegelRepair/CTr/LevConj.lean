module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Up
public import LeanEval.Ore.Lie.PSp.SiegelRepair.LevMove
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Finish
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Cases

/-!
# Conjugating the Siegel data by a Levi element `Lev(Q)`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma levM_eq_diag {Q Q' : Matrix (Fin n) (Fin n) K} (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1) :
    levM Q = fromBlocks Q 0 0 Q'ᵀ := by
  unfold levM; rw [Matrix.inv_eq_right_inv hQ]

/-- `X' = Lev(Q) X Lev(Q')` has blocks `Q a Q'`, `Q'ᵀ c Q'` in positions `(1,1)`, `(2,1)` -/
lemma levconj_blocks {Q Q' : Matrix (Fin n) (Fin n) K} (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1)
    (a b c d : Matrix (Fin n) (Fin n) K) :
    (levM Q * fromBlocks a b c d * levM Q').toBlocks₁₁ = Q * a * Q' ∧
    (levM Q * fromBlocks a b c d * levM Q').toBlocks₂₁ = Q'ᵀ * c * Q' := by
  have e1 := levM_eq_diag hQ hQ'
  have e2 : levM Q' = fromBlocks Q' 0 0 Qᵀ := by
    apply levM_eq_diag hQ' hQ
  rw [e1, e2]
  simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]

lemma data0_levconj [Finite K] {g : GL (Fin n ⊕ Fin n) K} (hg : g ∈ StatedSp n K)
    {C B : Matrix (Fin n) (Fin n) K} {A : GL (Fin n) K} (hD : SiegelData0 g C B A)
    {Q Q' : Matrix (Fin n) (Fin n) K} (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1) :
    ∃ (C' B' : Matrix (Fin n) (Fin n) K) (A' : GL (Fin n) K), SiegelData0 g C' B' A' ∧
      (A' : Matrix (Fin n) (Fin n) K) = Q * A * Q' ∧ C' = Q'ᵀ * C * Q' := by
  obtain ⟨hCs, hBs, hdet, k0, hk⟩ := hD
  have hQu : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQ
  have hQ'u : IsUnit Q'.det := Matrix.isUnit_det_of_right_inverse hQ'
  have lq : levM Q * levM Q' = 1 := by rw [levM_mul, hQ, levM_one]
  have sq := isSp_levM hQu
  have sq' := isSp_levM hQ'u
  set c := spGL _ sq
  have hc : c⁻¹ = spGL _ sq' := spGL_inv sq sq' lq
  set k : StatedSp n K := c * k0 with hkdef
  set X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := spLow C * spLev A * spUp B with hX
  have hM : ((((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = levM Q * X * levM Q' := by
    rw [hkdef, conj_coe, Units.val_mul, Units.val_mul, hk]
    have : (((c : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) =
        ((spGL _ sq' : StatedSp n K) : GL (Fin n ⊕ Fin n) K) := by
      have := congrArg (fun x : StatedSp n K => (x : GL (Fin n ⊕ Fin n) K)) hc
      simpa using this
    rw [this]; rfl
  have hsp : IsSp (levM Q * X * levM Q') := by
    rw [← hM]
    have := isSp_of_mem (k * ⟨g, hg⟩ * k⁻¹)
    simpa using this
  have hXe : X = fromBlocks (A : Matrix (Fin n) (Fin n) K) ((A : Matrix (Fin n) (Fin n) K) * B)
      (C * (A : Matrix (Fin n) (Fin n) K))
      (C * (A : Matrix (Fin n) (Fin n) K) * B + ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ) := by
    rw [hX]
    simp only [spLow, spUp, spLev, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc, Matrix.mul_add]
  obtain ⟨h11, h21⟩ := levconj_blocks hQ hQ' (A : Matrix (Fin n) (Fin n) K) _ _ _
  rw [← hXe] at h11 h21
  have hAu : IsUnit (A : Matrix (Fin n) (Fin n) K).det := (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
  have hPu : IsUnit (Q * (A : Matrix (Fin n) (Fin n) K) * Q').det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (hQu.mul hAu).mul hQ'u
  have hdetP : (Q * (A : Matrix (Fin n) (Fin n) K) * Q').det = 1 := by
    rw [det_conj hQ, hdet]
  obtain ⟨C', B', hC', hB', hform⟩ := siegel_form_of_sp hsp (by rw [h11]; exact hPu)
  rw [h11] at hform
  set P : Matrix (Fin n) (Fin n) K := Q * (A : Matrix (Fin n) (Fin n) K) * Q' with hPdef
  let A' : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero P
    (by rw [hdetP]; exact one_ne_zero)
  have hA' : (A' : Matrix (Fin n) (Fin n) K) = P := rfl
  have hform' : ((((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C' * spLev A' * spUp B' := by
    rw [hM, hform, coe_spLev_eq, hA']; rfl
  refine ⟨C', B', A', ⟨hC', hB', by rw [hA']; exact hdetP, k, hform'⟩, hA', ?_⟩
  have e21 : C' * P = Q'ᵀ * (C * (A : Matrix (Fin n) (Fin n) K)) * Q' := by
    have := congrArg Matrix.toBlocks₂₁ hform
    rw [h21] at this
    rw [this]
    simp [spLow, spUp, Matrix.fromBlocks_multiply]
  have hAi : (A : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hAu
  have hPinv : P⁻¹ = Q * (A : Matrix (Fin n) (Fin n) K)⁻¹ * Q' := by
    apply Matrix.inv_eq_right_inv
    calc P * (Q * (A : Matrix (Fin n) (Fin n) K)⁻¹ * Q')
        = Q * ((A : Matrix (Fin n) (Fin n) K) * (Q' * Q) * (A : Matrix (Fin n) (Fin n) K)⁻¹) * Q' := by
          simp only [hPdef, Matrix.mul_assoc]
      _ = 1 := by rw [hQ', Matrix.mul_one, hAi, Matrix.mul_one, hQ]
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hPu
  calc C' = C' * (P * P⁻¹) := by rw [hPP, Matrix.mul_one]
    _ = (C' * P) * P⁻¹ := (Matrix.mul_assoc C' P P⁻¹).symm
    _ = Q'ᵀ * C * Q' := by
      rw [e21, hPinv]
      calc Q'ᵀ * (C * (A : Matrix (Fin n) (Fin n) K)) * Q' * (Q * (A : Matrix (Fin n) (Fin n) K)⁻¹ * Q')
          = Q'ᵀ * C * ((A : Matrix (Fin n) (Fin n) K) * (Q' * Q) * (A : Matrix (Fin n) (Fin n) K)⁻¹) * Q' := by
            simp only [Matrix.mul_assoc]
        _ = Q'ᵀ * C * Q' := by rw [hQ', Matrix.mul_one, hAi, Matrix.mul_one]

end CFSG.LeanEval.Ore
