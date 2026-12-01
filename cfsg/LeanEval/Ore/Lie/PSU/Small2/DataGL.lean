module

public import LeanEval.Ore.Lie.PSU.Small2.UReg
public import LeanEval.Ore.Lie.GLNielsen.InvFrev
public import LeanEval.Ore.Lie.GLNielsen.DetFix

/-!
# `glData_of_cyc`: GL-level Levi data from cyclic data (P2, shared by the even and odd routes)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.GLNielsen CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- `ā ∈ GL` with cyclic `a`, cyclic `a⁻¹ l` (reciprocal charpoly): the conjugator `Q` with
`σ`-fixed determinant, and regularity of the two radicals. -/
theorem glData_of_cyc (a l : GL (Fin m) K) (f : K[X])
    (hA : IsCyc (a : Matrix (Fin m) (Fin m) K) f)
    (hB : IsCyc ((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (frev f))
    (hur : UReg σ f) (hf0σ : σ (f.coeff 0) = f.coeff 0)
    (hfix : ∀ t : Kˣ, ∃ Z : Matrix (Fin m) (Fin m) K,
      Commute Z (a : Matrix (Fin m) (Fin m) K) ∧ IsUnit Z.det ∧ σ (t * Z.det) = t * Z.det) :
    ∃ Q : GL (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K).det = σ (a : Matrix (Fin m) (Fin m) K).det ∧
      (Q : Matrix (Fin m) (Fin m) K).det = σ (Q : Matrix (Fin m) (Fin m) K).det ∧
      Q * a⁻¹ * Q⁻¹ = a⁻¹ * l ∧
      (∀ X : Matrix (Fin m) (Fin m) K,
        (a : Matrix (Fin m) (Fin m) K) * X *
          (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = X → X = 0) ∧
      (∀ Y : Matrix (Fin m) (Fin m) K,
        (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
          (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y → Y = 0) ∧
      ((a : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0 ∧
      (((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0 := by
  have hfm : f.Monic := hA.monic
  have hdeta : (a : Matrix (Fin m) (Fin m) K).det = (-1) ^ m * f.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hA.1]; simp
  have hf0 : f.coeff 0 ≠ 0 := by
    intro h
    have := (Matrix.isUnit_iff_isUnit_det (a : Matrix (Fin m) (Fin m) K)).1 a.isUnit
    rw [hdeta, h, mul_zero] at this
    exact not_isUnit_zero this
  have hAi : IsCyc ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (frev f) := by
    have := isCyc_inv_frev hA hf0
    rwa [← Matrix.coe_units_inv] at this
  obtain ⟨Q0, hQ0⟩ := isCyc_conj hAi hB
  have hQ0' : Q0 * a⁻¹ * Q0⁻¹ = a⁻¹ * l := by
    apply Units.ext; simpa using hQ0.symm
  obtain ⟨Z, hZc, hZu, hZs⟩ := hfix (Units.mk0 _ (((Matrix.isUnit_iff_isUnit_det (Q0 : Matrix (Fin m) (Fin m) K)).1 Q0.isUnit).ne_zero))
  have hZU : IsUnit Z := (Matrix.isUnit_iff_isUnit_det Z).2 hZu
  set Z' : GL (Fin m) K := hZU.unit with hZ'
  have hZa : Z' * a = a * Z' := by
    apply Units.ext; exact hZc.eq
  have hZai : Z' * a⁻¹ = a⁻¹ * Z' := by
    calc Z' * a⁻¹ = a⁻¹ * (a * Z') * a⁻¹ := by group
      _ = a⁻¹ * (Z' * a) * a⁻¹ := by rw [hZa]
      _ = a⁻¹ * Z' := by group
  refine ⟨Q0 * Z', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdeta, map_mul, map_pow, map_neg, map_one, hf0σ]
  · simp only [Units.val_mul, Matrix.det_mul]
    have : ((Z' : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Z := rfl
    rw [this]
    simpa using hZs.symm
  · have : Q0 * Z' * a⁻¹ * (Q0 * Z')⁻¹ = Q0 * (Z' * a⁻¹) * Z'⁻¹ * Q0⁻¹ := by group
    rw [this, hZai]
    calc Q0 * (a⁻¹ * Z') * Z'⁻¹ * Q0⁻¹ = Q0 * a⁻¹ * Q0⁻¹ := by group
      _ = _ := hQ0'
  · exact fun X h => hU_of_ureg σ a f hA.1 hur X h
  · exact fun Y h => hV_of_ureg σ a l f hfm hf0 hB.1 hur Y h
  · exact det_sub_one_a σ a f hA.1 hur
  · exact det_sub_one_b σ a l f hfm hf0 hB.1 hur

end CFSG.LeanEval.Ore.SUn.Small2
