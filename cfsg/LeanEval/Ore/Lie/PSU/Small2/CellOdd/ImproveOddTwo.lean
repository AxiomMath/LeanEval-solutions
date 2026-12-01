module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.CoreOdd
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.OddHerm

/-!
# Leaf (II), `q = 2`: the `Y ≠ 0` core for odd `n`

At `q = 2` with `l` scalar, conjugation by the `radUO` element with `u = 0`, `X1 = J R` (`R` Hermitian)
turns the corner `D` into `D (1 + T R)`, `T = Y1 J`.  `herm_core_odd` gives `R` with
`det (1 + T R) = 1` and `T R` nonscalar.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

/-- the `Y ≠ 0` core at `q = 2` -/
theorem oddUCore_two {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : q = 2) (hm : 2 ≤ m) : OddUCore σ m := by
  subst hq
  have hK4 : Nat.card K = 4 := by simpa using hK
  obtain ⟨h2, -, -⟩ := field_two_facts hσq hK rfl
  intro x z hx hz l v Y1 Y2 hzY hY hg hlfix hl
  obtain ⟨a, hla⟩ := hl
  obtain ⟨v', Y1', Y2', hzY', hrel⟩ := radVO_Y hσ hz
  have hYY : fromCols Y1' Y2' = fromCols Y1 Y2 := lowB_fromCols (hzY'.symm.trans hzY)
  obtain ⟨rfl, rfl⟩ := fromCols_inj hYY
  have hJJ := Jm_mul_Jm (K := K) m
  have hTrel := T_rel Y1' Y2' hrel
  set T : Matrix (Fin m) (Fin m) K := Y1' * Jm K m with hT
  have hTy : ∀ i j, T i j + σ (T j i) = Y2' i 0 * σ (Y2' j 0) := by
    intro i j
    have := congrFun (congrFun hTrel i) j
    simp [adjM, Matrix.mul_apply] at this
    linear_combination this - (Y2' i 0 * σ (Y2' j 0)) * h2
  have hT0 : T ≠ 0 := by
    intro h0
    rcases hY with hY | hY
    · apply hY
      calc Y1' = Y1' * (Jm K m * Jm K m) := by rw [hJJ, Matrix.mul_one]
        _ = T * Jm K m := by rw [hT, Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    · apply hY
      ext i c
      have hc : c = 0 := Subsingleton.elim _ _
      subst hc
      have := hTy i i
      rw [h0] at this
      simp only [Matrix.zero_apply, map_zero, add_zero] at this
      have h3 : Y2' i 0 * σ (Y2' i 0) = 0 := this.symm
      rcases mul_eq_zero.1 h3 with h | h
      · simpa using h
      · have := (map_eq_zero σ).1 h; simpa using this
  obtain ⟨R, hRh, hdetR, hns⟩ := herm_core_odd hK4 hσq hσ hm hTy hT0
  have h2' : ∀ A : Matrix (Fin m) (Fin m) K, A + A = 0 := fun A => by
    rw [← two_smul K A, h2, zero_smul]
  have hX2 : (0 : Matrix (Fin 1) (Fin m) K) = -(adjM σ (0 : Matrix (Fin m) (Fin 1) K) * Jm K m) := by
    simp [adjM_zero]
  have hX1 : Jm K m * (Jm K m * R) + adjM σ (Jm K m * (Jm K m * R)) +
      (Jm K m * (0 : Matrix (Fin m) (Fin 1) K)) * adjM σ (Jm K m * (0 : Matrix (Fin m) (Fin 1) K)) = 0 := by
    rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul, hRh]
    simp [h2']
  have hΦ : Y1' * (-(Jm K m * R) + (0 : Matrix (Fin m) (Fin 1) K) * (0 : Matrix (Fin 1) (Fin m) K)) +
      Y2' * (-(0 : Matrix (Fin 1) (Fin m) K)) = -(T * R) := by
    simp [hT, Matrix.mul_assoc]
  have hΦ' : 1 + (Y1' * (-(Jm K m * R) + (0 : Matrix (Fin m) (Fin 1) K) * (0 : Matrix (Fin 1) (Fin m) K)) +
      Y2' * (-(0 : Matrix (Fin 1) (Fin m) K))) = 1 + T * R := by
    rw [hΦ, ← sub_eq_add_neg, char2_sub h2]
  have hunit : IsUnit (1 + (Y1' * (-(Jm K m * R) + (0 : Matrix (Fin m) (Fin 1) K) *
      (0 : Matrix (Fin 1) (Fin m) K)) + Y2' * (-(0 : Matrix (Fin 1) (Fin m) K)))) := by
    rw [hΦ', Matrix.isUnit_iff_isUnit_det, hdetR]; exact isUnit_one
  obtain ⟨c, hc, x', hx', z', hz', l', d', hd', hdet', heq, hDm⟩ :=
    conjU_odd hσ hx hz hzY l 1 hg (u := 0) (X1 := Jm K m * R) (X2 := 0) hX2 hX1 hunit
  rw [hΦ'] at hDm
  have ha : a ≠ 0 := scalar_ne_zero_o (by omega) hla
  have hdD := congrArg Matrix.det hDm
  rw [Dm_det, det_mul, Dm_det, hdetR, mul_one, ← hlfix] at hdD
  have hw0 : (l' : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 l'.isUnit))
  have hl0 : (l : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 l.isUnit))
  have hσw : σ (l' : Matrix (Fin m) (Fin m) K).det = (l : Matrix (Fin m) (Fin m) K).det := by
    have h1' := congrArg (·⁻¹) hdD
    simpa using h1'
  have hwfix : (l' : Matrix (Fin m) (Fin m) K).det = σ (l' : Matrix (Fin m) (Fin m) K).det := by
    have h3 := congrArg σ hσw
    rw [hσ, ← hlfix] at h3
    rw [hσw]; exact h3.symm ▸ hσw ▸ rfl
  have hd1 : d' = 1 := by
    apply Units.ext
    have := hdet'
    rw [← hwfix] at this
    simpa using mul_left_cancel₀ hw0 (this.trans (mul_one _).symm)
  subst hd1
  refine ⟨c, radUO_le_SUn hc, x', hx', z', hz', l', hwfix, ?_, heq⟩
  intro b hb
  rw [Dm_scalar (by omega) hla, Dm_scalar (by omega) hb] at hDm
  have hb0 := scalar_ne_zero_o (by omega) hb
  have hσa : σ a ≠ 0 := by rw [map_ne_zero]; exact ha
  have hσb : σ b ≠ 0 := by rw [map_ne_zero]; exact hb0
  apply hns ((σ a) * (σ b)⁻¹ - 1)
  have h3 : (σ a)⁻¹ • (T * R) = ((σ b)⁻¹ - (σ a)⁻¹) • (1 : Matrix (Fin m) (Fin m) K) := by
    have : (σ a)⁻¹ • (1 : Matrix (Fin m) (Fin m) K) * (1 + T * R) = (σ b)⁻¹ • 1 := hDm.symm
    rw [smul_mul_assoc, Matrix.one_mul, smul_add] at this
    rw [sub_smul]
    exact eq_sub_of_add_eq' this
  have h4 := congrArg (fun M => σ a • M) h3
  simp only [smul_smul, mul_inv_cancel₀ hσa, one_smul] at h4
  rw [h4]; congr 1; field_simp

end CFSG.LeanEval.Ore.SUn.Cell
