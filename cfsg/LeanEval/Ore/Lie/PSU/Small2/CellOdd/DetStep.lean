module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ExistsP
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.DetClass
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Field2
public import LeanEval.Ore.Lie.PSU.Small.Cell13
public import LeanEval.Ore.Lie.PSU.Small.Cell30
public import LeanEval.Ore.Lie.PSU.Small.Cell26

/-!
# The determinant-class step (odd `n`): conjugating by a rank-one Heisenberg element
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open CFSG.LeanEval.Ore.SUn.CellOdd

open Matrix

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

/-- If the `W'`-corner has σ-fixed determinant, the `ldu_odd` data has `d = 1`. -/
theorem d_eq_one_of_corner {g : GL (Fin (m + 1 + m)) K} {x z : GL (Fin (m + 1 + m)) K}
    (hx : x ∈ radUO σ m) (hz : z ∈ radVO σ m) (hσ : ∀ x, σ (σ x) = x)
    (l : GL (Fin m) K) (d : Kˣ) (hgeq : g = x * levEltO σ m l d * z)
    (hdet : (l : Matrix (Fin m) (Fin m) K).det * d = σ (l : Matrix (Fin m) (Fin m) K).det)
    (hfix : σ (toBlocks₂₂ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))).det =
      (toBlocks₂₂ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))).det) :
    d = 1 := by
  obtain ⟨A, B, Y1, Y2, hrr, -⟩ := ldu_blocks hx hz l d
  rw [← hgeq] at hrr
  rw [hrr, toBlocks_fromBlocks₂₂, det_Dm, map_inv₀, hσ] at hfix
  have hl0 : (l : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 l.isUnit).ne_zero
  have hfix' : (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det :=
    inv_injective hfix
  rw [← hfix'] at hdet
  have : (l : Matrix (Fin m) (Fin m) K).det * d = (l : Matrix (Fin m) (Fin m) K).det * 1 := by
    rw [hdet, mul_one]
  exact Units.ext (mul_left_cancel₀ hl0 this)

/-- the `W'`-corner block of `Lev(l)` -/
@[expose] noncomputable def Dmat (σ : K →+* K) (l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K :=
  Jm K m * adjM σ ((l⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m

theorem adj_entry (M : Matrix (Fin 1) (Fin 1) K) : adjM σ M 0 0 = σ (M 0 0) := by
  simp [adjM]

theorem hκρ_of (hσ : ∀ x, σ (σ x) = x) (Tm : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K)
    (hT : Tm + adjM σ Tm = -(Y2 * adjM σ Y2)) (p : Matrix (Fin m) (Fin 1) K) :
    (adjM σ p * Tm * p) 0 0 + σ ((adjM σ p * Tm * p) 0 0) +
      (adjM σ p * Y2) 0 0 * σ ((adjM σ p * Y2) 0 0) = 0 := by
  have h := congrArg (fun M => (adjM σ p * M * p) 0 0) hT
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_apply,
    Matrix.neg_apply] at h
  have e1 : (adjM σ p * adjM σ Tm * p) 0 0 = σ ((adjM σ p * Tm * p) 0 0) := by
    rw [← adj_entry, adjM_mul, adjM_mul, adjM_adjM hσ, Matrix.mul_assoc]
  have e2 : (adjM σ p * (Y2 * adjM σ Y2) * p) 0 0 =
      (adjM σ p * Y2) 0 0 * σ ((adjM σ p * Y2) 0 0) := by
    rw [← adj_entry, adjM_mul, adjM_adjM hσ]
    have : adjM σ p * (Y2 * adjM σ Y2) * p = (adjM σ p * Y2) * (adjM σ Y2 * p) := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_apply, Fin.sum_univ_one]
  rw [e1, e2] at h
  linear_combination h

theorem det_step {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hne : ∃ x, σ x ≠ x)
    {g : GL (Fin (m + 1 + m)) K} (hg : g ∈ SUn σ (m + 1 + m)) (l : GL (Fin m) K)
    (A : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) (B : Matrix (Fin m ⊕ Fin 1) (Fin m) K)
    (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K)
    (hrr : rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
      fromBlocks A B (Dmat σ l * fromCols Y1 Y2) (Dmat σ l))
    (hrel : Jm K m * Y1 + adjM σ Y1 * Jm K m + Jm K m * Y2 * adjM σ Y2 * Jm K m = 0)
    (hY : Y1 ≠ 0 ∨ Y2 ≠ 0) :
    ∃ c ∈ radUO σ m, ∃ x' ∈ radUO σ m, ∃ z' ∈ radVO σ m, ∃ l' : GL (Fin m) K,
      (l' : Matrix (Fin m) (Fin m) K).det = σ (l' : Matrix (Fin m) (Fin m) K).det ∧
      c * g * c⁻¹ = x' * levEltO σ m l' 1 * z' := by
  classical
  obtain ⟨a0, ha0⟩ := exists_trace_one hσ hne
  obtain ⟨c0, hc0, hc0σ⟩ := exists_skew_const hσ hne
  set tr1 : K := -a0 with htr1
  have htr : tr1 + σ tr1 = 1 := by rw [htr1, map_neg]; linear_combination -ha0
  set Tm : Matrix (Fin m) (Fin m) K := Y1 * Jm K m with hTm
  have hT := T_rel Y1 Y2 hrel
  have hTne : Tm ≠ 0 ∨ Y2 ≠ 0 := by
    rcases hY with h | h
    · left
      intro h0
      apply h
      have : Y1 = Tm * Jm K m := by rw [hTm, Matrix.mul_assoc, Jm_mul_Jm, Matrix.mul_one]
      rw [this, h0, Matrix.zero_mul]
    · right; exact h
  obtain ⟨p, hp⟩ := exists_p hσ hne Tm Y2 hT hTne
  set κ : K := (adjM σ p * Tm * p) 0 0 with hκ
  set ρ : K := (adjM σ p * Y2) 0 0 with hρ
  have hκρ : κ + σ κ + ρ * σ ρ = 0 := hκρ_of hσ Tm Y2 hT p
  have hne2 : κ ≠ 0 ∨ ρ ≠ 0 := hp
  set a0' : K := (Dmat σ l).det with ha0'
  have ha0n : a0' ≠ 0 := by
    rw [ha0', Dmat, det_Dm]
    exact inv_ne_zero ((map_ne_zero σ).2 ((Matrix.isUnit_iff_isUnit_det _).1 l.isUnit).ne_zero)
  obtain ⟨lam, t, htσ, hΔ0, hΔ⟩ := CellOdd.det_class_exists σ hσ
    (norm_surj2 σ hσq hK hq) (trace_surj2 σ hσq hσ hK hq)
    tr1 c0 κ ρ a0' htr hc0 hc0σ hκρ hne2 ha0n
  set c1 : K := σ tr1 * (lam * σ lam) + t * c0 with hc1def
  have hc1 : c1 + σ c1 = lam * σ lam := by
    rw [hc1def, map_add, map_mul, map_mul, map_mul, hσ, hσ, htσ, hc0σ]
    linear_combination (lam * σ lam) * htr
  obtain ⟨c, hcU, hcrr, hcinv⟩ := exists_radUO hσ (uPar p lam) (X1Par σ p lam c1) (X2Par σ p lam)
    rfl (hX1_par hσ p lam c1 hc1)
  have hcSU : c ∈ SUn σ (m + 1 + m) := radUO_le_SUn hcU
  have hg'SU : c * g * c⁻¹ ∈ SUn σ (m + 1 + m) :=
    (SUn σ _).mul_mem ((SUn σ _).mul_mem hcSU hg) ((SUn σ _).inv_mem hcSU)
  set e : Matrix (Fin m) (Fin 1) K := -(c1 • (Tm * p)) + σ lam • Y2 with he
  have hcorner : toBlocks₂₂ (rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = Dmat σ l * (1 + e * adjM σ p) := by
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hcrr, hcinv, hrr, corner_upB,
      Matrix.mul_assoc, fromCols_mul_fromRows'']
    have := phi_alg (σ := σ) Y1 Y2 p lam c1
    rw [this, Matrix.mul_add, Matrix.mul_one]
  -- the determinant of the corner
  have hdetΦ : (1 + e * adjM σ p).det = 1 + σ lam * ρ - c1 * κ := by
    have h1 : adjM σ p * e = -(c1 • (adjM σ p * Tm * p)) + σ lam • (adjM σ p * Y2) := by
      rw [he, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul]
      simp only [hTm, Matrix.mul_assoc]
    rw [Matrix.det_one_add_mul_comm, Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq]
    change 1 + (adjM σ p * e) 0 0 = _
    rw [h1]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hκ, ← hρ]
    ring
  have hc1' : c1 = σ tr1 * lam * σ lam + t * c0 := by rw [hc1def, mul_assoc]
  have hdetcorner : (toBlocks₂₂ (rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))).det =
      a0' * (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ) := by
    rw [hcorner, Matrix.det_mul, hdetΦ, ← hc1', ha0']
  have hunit : IsUnit (toBlocks₂₂ (rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
      Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdetcorner]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero ha0n hΔ0)
  obtain ⟨x', hx', z', hz', l', d', hd', hgeq', hdet'⟩ := ldu_odd hσ _ hg'SU hunit
  have hd1 : d' = 1 := by
    refine d_eq_one_of_corner hx' hz' hσ l' d' hgeq' hdet' ?_
    rw [hdetcorner]
    exact hΔ
  subst hd1
  refine ⟨c, hcU, x', hx', z', hz', l', ?_, hgeq'⟩
  simpa using hdet'
