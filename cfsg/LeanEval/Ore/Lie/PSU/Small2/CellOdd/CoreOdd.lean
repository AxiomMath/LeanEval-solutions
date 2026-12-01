module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ArithOdd
public import LeanEval.Ore.Lie.PSU.Small2.Cell.Field
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Field2

/-!
# The `Y ≠ 0` core of leaf (II) for `q ≥ 3` (odd `n`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the property the `Y ≠ 0` core must establish -/
@[expose] def OddUCore (σ : K →+* K) (m : ℕ) : Prop :=
  ∀ {x z : GL (Fin (m + 1 + m)) K}, x ∈ radUO σ m → z ∈ radVO σ m → ∀ (l : GL (Fin m) K)
    {v : Matrix (Fin 1) (Fin m) K} {Y1 : Matrix (Fin m) (Fin m) K} {Y2 : Matrix (Fin m) (Fin 1) K},
    rrO K m (z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = lowB m v Y1 Y2 →
    (Y1 ≠ 0 ∨ Y2 ≠ 0) → x * levEltO σ m l 1 * z ∈ SUn σ (m + 1 + m) →
    (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det →
    (∃ a : K, (l : Matrix (Fin m) (Fin m) K) = a • 1) →
    ∃ c ∈ SUn σ (m + 1 + m), ∃ x' ∈ radUO σ m, ∃ z' ∈ radVO σ m, ∃ l' : GL (Fin m) K,
      (l' : Matrix (Fin m) (Fin m) K).det = σ (l' : Matrix (Fin m) (Fin m) K).det ∧
      (∀ a : K, (l' : Matrix (Fin m) (Fin m) K) ≠ a • 1) ∧
      c * (x * levEltO σ m l 1 * z) * c⁻¹ = x' * levEltO σ m l' 1 * z'

theorem adjM_scalar_o (a : K) : adjM σ ((a • 1 : Matrix (Fin m) (Fin m) K)) = σ a • 1 := by
  ext i j; by_cases h : i = j <;> simp [adjM, Matrix.one_apply, h, eq_comm]

theorem scalar_ne_zero_o (hm : 1 ≤ m) {l : GL (Fin m) K} {a : K}
    (hla : (l : Matrix (Fin m) (Fin m) K) = a • 1) : a ≠ 0 := by
  rintro rfl
  have h : (l : Matrix (Fin m) (Fin m) K) * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← Units.val_mul]; simp
  rw [hla, zero_smul, Matrix.zero_mul] at h
  have := congrFun (congrFun h ⟨0, hm⟩) ⟨0, hm⟩
  simp at this

theorem inv_scalar_o {l : GL (Fin m) K} {a : K} (hla : (l : Matrix (Fin m) (Fin m) K) = a • 1)
    (ha : a ≠ 0) : ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = a⁻¹ • 1 := by
  have h : (l : Matrix (Fin m) (Fin m) K) * ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
    rw [← Units.val_mul]; simp
  rw [hla] at h
  have := congrArg (fun M => (a⁻¹ • (1 : Matrix (Fin m) (Fin m) K)) * M) h
  simpa [smul_mul_assoc, smul_smul, ha] using this

theorem Dm_scalar {l : GL (Fin m) K} {a : K} (hm : 1 ≤ m)
    (hla : (l : Matrix (Fin m) (Fin m) K) = a • 1) : Dm σ l = (σ a)⁻¹ • 1 := by
  have ha := scalar_ne_zero_o hm hla
  unfold Dm
  rw [inv_scalar_o hla ha, adjM_scalar_o, map_inv₀, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Jm_mul_Jm]

theorem Dm_det (l : GL (Fin m) K) : (Dm σ l).det = (σ (l : Matrix (Fin m) (Fin m) K).det)⁻¹ :=
  det_Dm l

theorem col_row_scalar_false (hm : 2 ≤ m) {e p : Matrix (Fin m) (Fin 1) K}
    (hne : e * adjM σ p ≠ 0) (γ : K) (h : e * adjM σ p = γ • 1) : False := by
  have hγ : γ ≠ 0 := by
    rintro rfl; exact hne (by simpa using h)
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => by simp [i, j, Fin.ext_iff] at h
  have h1 := congrFun (congrFun h i) i
  have h2 := congrFun (congrFun h j) j
  have h3 := congrFun (congrFun h i) j
  simp [Matrix.mul_apply, adjM, Matrix.one_apply, hij] at h1 h2 h3
  have hei : e i 0 ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1; exact hγ h1.symm
  have hpj : p j 0 ≠ 0 := by
    intro h0; rw [h0] at h2; simp at h2; exact hγ h2.symm
  rcases h3 with h3 | h3
  · exact hei h3
  · exact hpj h3

theorem oddConsts_of [Finite K] {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) : OddConsts σ := by
  obtain ⟨c0, hc0, hc0s⟩ := exists_skew_const hσ (exists_not_fixed hσq hK (by omega))
  obtain ⟨x, hx, hx0⟩ := exists_norm_ne_one hσq hK hq
  obtain ⟨tr1, htr⟩ := CFSG.LeanEval.Ore.SUn.CellOdd.trace_surj2 σ hσq hσ hK (by omega) 1 (map_one σ)
  have hσx : σ x ≠ 0 := by rw [map_ne_zero]; exact hx0
  exact ⟨c0, 1, x * σ x, tr1, hc0, hc0s, one_ne_zero, mul_ne_zero hx0 hσx, fun h => hx h.symm,
    map_one σ, by rw [map_mul, hσ, mul_comm], htr⟩

/-- the move datum that the `Y ≠ 0` core needs (any `q`) -/
@[expose] def MoveExists (σ : K →+* K) (m : ℕ) : Prop :=
  ∀ (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K),
    Jm K m * Y1 + adjM σ Y1 * Jm K m + Jm K m * Y2 * adjM σ Y2 * Jm K m = 0 →
    (Y1 ≠ 0 ∨ Y2 ≠ 0) →
    ∃ (p : Matrix (Fin m) (Fin 1) K) (lam c1 : K), c1 + σ c1 = lam * σ lam ∧
      eOf σ Y1 Y2 p lam c1 * adjM σ p ≠ 0 ∧ 1 + sp σ p (eOf σ Y1 Y2 p lam c1) ≠ 0 ∧
      σ (1 + sp σ p (eOf σ Y1 Y2 p lam c1)) = 1 + sp σ p (eOf σ Y1 Y2 p lam c1)

theorem oddUCore_of_move (hσ : ∀ x, σ (σ x) = x) (hm : 2 ≤ m) (hmove : MoveExists σ m) :
    OddUCore σ m := by
  intro x z hx hz l v Y1 Y2 hzY hY hg hlfix hl
  obtain ⟨a, hla⟩ := hl
  obtain ⟨v', Y1', Y2', hzY', hrel⟩ := radVO_Y hσ hz
  have hYY : fromCols Y1' Y2' = fromCols Y1 Y2 := lowB_fromCols (hzY'.symm.trans hzY)
  obtain ⟨rfl, rfl⟩ := fromCols_inj hYY
  obtain ⟨p, lam, c1, hc1, hne, hnz, hfix⟩ := hmove Y1' Y2' hrel hY
  set e := eOf σ Y1' Y2' p lam c1 with he
  have hunit : IsUnit (1 + e * adjM σ p) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_one_add_col_adj]
    exact isUnit_iff_ne_zero.2 hnz
  obtain ⟨c, hc, x', hx', z', hz', l', d', hd', hdet', heq, hDm⟩ :=
    move_odd hσ hx hz hzY l 1 hg p lam c1 hc1 hunit
  have ha : a ≠ 0 := scalar_ne_zero_o (by omega) hla
  -- `det l'` is σ-fixed
  set Δ := 1 + sp σ p e with hΔ
  have hdD := congrArg Matrix.det hDm
  rw [Dm_det, det_mul, Dm_det, det_one_add_col_adj, ← hΔ, ← hlfix] at hdD
  have hw0 : (l' : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 l'.isUnit))
  have hl0 : (l : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 l.isUnit))
  have hσw : σ (l' : Matrix (Fin m) (Fin m) K).det = (l : Matrix (Fin m) (Fin m) K).det * Δ⁻¹ := by
    have h1 : (σ (l' : Matrix (Fin m) (Fin m) K).det)⁻¹ = ((l : Matrix (Fin m) (Fin m) K).det)⁻¹ * Δ := hdD
    have h1' := congrArg (·⁻¹) h1
    simp at h1'
    rw [h1']; ring
  have hwfix : (l' : Matrix (Fin m) (Fin m) K).det = σ (l' : Matrix (Fin m) (Fin m) K).det := by
    have h2 := congrArg σ hσw
    rw [hσ, map_mul, map_inv₀, hfix, ← hlfix] at h2
    rw [hσw]; exact h2
  have hd1 : d' = 1 := by
    apply Units.ext
    have := hdet'
    rw [← hwfix] at this
    simpa using mul_left_cancel₀ hw0 (this.trans (mul_one _).symm)
  subst hd1
  refine ⟨c, radUO_le_SUn hc, x', hx', z', hz', l', hwfix, ?_, heq⟩
  intro b hb
  rw [Dm_scalar (by omega) hla, Dm_scalar (by omega) hb] at hDm
  apply col_row_scalar_false hm hne (σ a * (σ b)⁻¹ - 1)
  have hb0 := scalar_ne_zero_o (by omega) hb
  have hσa : σ a ≠ 0 := by rw [map_ne_zero]; exact ha
  have hσb : σ b ≠ 0 := by rw [map_ne_zero]; exact hb0
  have h3 : (σ a)⁻¹ • (e * adjM σ p) = ((σ b)⁻¹ - (σ a)⁻¹) • (1 : Matrix (Fin m) (Fin m) K) := by
    have : (σ a)⁻¹ • (1 : Matrix (Fin m) (Fin m) K) * (1 + e * adjM σ p) = (σ b)⁻¹ • 1 := hDm.symm
    rw [smul_mul_assoc, Matrix.one_mul, smul_add] at this
    rw [sub_smul]
    exact eq_sub_of_add_eq' this
  have h4 := congrArg (fun M => σ a • M) h3
  simp only [smul_smul, mul_inv_cancel₀ hσa, one_smul] at h4
  rw [h4]; congr 1; field_simp

theorem oddUCore_ge3 [Finite K] {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) (hm : 2 ≤ m) : OddUCore σ m :=
  oddUCore_of_move hσ hm (fun Y1 Y2 hrel hY =>
    exists_move hσ hm (oddConsts_of hσq hσ hK hq) Y1 Y2 hrel hY)

end CFSG.LeanEval.Ore.SUn.Cell
