module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SmallLeviOdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SmallLeviPlus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SmallLeviMinus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Levi

/-!
# The small Levi lemma for `Ω` (node `qs-o-smalllevi`)

For `l ∈ L ∩ Ω` there are `a₀ ∈ SL_m(K)` and `u₁,u₃,u₅ ∈ R⁺`, `u₂,u₄ ∈ R⁻` with
`l = d(a₀) · u₁u₂u₃u₄u₅` (`oslv_odd`, `oslv_plus`, `oslv_minus` for the three corpus models).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem oslv_dMat_mulVec (a : GL (Fin m) K) (v : OI m κ → K) :
    (dMat m κ a : Matrix (OI m κ) (OI m κ) K) *ᵥ v =
      omp_ins ((a : Matrix (Fin m) (Fin m) K) *ᵥ vx v) (vz v)
        (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *ᵥ vy v) := by
  funext r
  rcases r with (i | k) | j
  · simp [dMat, Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, omp_ins, vx,
      vy, vz, Matrix.one_apply]
  · simp [dMat, Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, omp_ins, vx,
      vy, vz, Matrix.one_apply]
  · simp [dMat, Matrix.fromBlocks, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, omp_ins, vx,
      vy, vz, Matrix.one_apply]

/-- Diagonal blocks of a matrix indexed by `OI m κ`. -/
@[expose] def oslvBlkX (l : GL (OI m κ) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i i' => (l : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inl i'))
@[expose] def oslvBlkZ (l : GL (OI m κ) K) : Matrix κ κ K :=
  Matrix.of fun k k' => (l : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inr k'))
@[expose] def oslvBlkY (l : GL (OI m κ) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun j j' => (l : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inr j')

theorem oslv_Lg_mulVec {M₀ : Matrix κ κ K} {l : GL (OI m κ) K} (hl : l ∈ Lg m M₀)
    (v : OI m κ → K) :
    (l : Matrix (OI m κ) (OI m κ) K) *ᵥ v =
      omp_ins (oslvBlkX l *ᵥ vx v) (oslvBlkZ l *ᵥ vz v) (oslvBlkY l *ᵥ vy v) := by
  funext r
  rcases r with (i | k) | j
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, omp_ins, Sum.elim_inl]
    have h1 : ∀ k, (l : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inr k)) = 0 :=
      fun k => Lg_blockdiag hl (by simp [rk])
    have h2 : ∀ j, (l : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inr j) = 0 :=
      fun j => Lg_blockdiag hl (by simp [rk])
    simp [h1, h2, oslvBlkX, vx]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, omp_ins, Sum.elim_inl,
      Sum.elim_inr]
    have h1 : ∀ i, (l : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inl i)) = 0 :=
      fun i => Lg_blockdiag hl (by simp [rk])
    have h2 : ∀ j, (l : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j) = 0 :=
      fun j => Lg_blockdiag hl (by simp [rk])
    simp [h1, h2, oslvBlkZ, vz]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, omp_ins, Sum.elim_inr]
    have h1 : ∀ i, (l : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inl i)) = 0 :=
      fun i => Lg_blockdiag hl (by simp [rk])
    have h2 : ∀ k, (l : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inr k)) = 0 :=
      fun k => Lg_blockdiag hl (by simp [rk])
    simp [h1, h2, oslvBlkY, vy]

theorem oslv_Lg_isoZ {M₀ : Matrix κ κ K} {l : GL (OI m κ) K} (hl : l ∈ Lg m M₀)
    (z : κ → K) : oslvQ M₀ (oslvBlkZ l *ᵥ z) = oslvQ M₀ z := by
  have h := hl.1.1 (omp_ins 0 z 0)
  rw [oslv_Lg_mulVec hl] at h
  simpa [Qf, oslvQ] using h

theorem oslv_Lg_AD {M₀ : Matrix κ κ K} {l : GL (OI m κ) K} (hl : l ∈ Lg m M₀) :
    (oslvBlkX l)ᵀ * oslvBlkY l = 1 := by
  have key : ∀ x y : Fin m → K, (oslvBlkX l *ᵥ x) ⬝ᵥ (oslvBlkY l *ᵥ y) = x ⬝ᵥ y := by
    intro x y
    have h := hl.1.1 (omp_ins x 0 y)
    rw [oslv_Lg_mulVec hl] at h
    simpa [Qf] using h
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
  simp only [dotProduct_single, single_dotProduct] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [dotProduct, Matrix.col_apply, Matrix.transpose_apply] at this ⊢
  rw [this]
  simp [Pi.single_apply, eq_comm]

theorem oslv_diag_apply (j₀ : Fin m) (c : K) (x : Fin m → K) :
    (Matrix.diagonal (Function.update (1 : Fin m → K) j₀ c) *ᵥ x) = x + Pi.single j₀ ((c - 1) * x j₀) := by
  funext i
  by_cases hi : i = j₀
  · subst hi; simp [Matrix.mulVec_diagonal]; ring
  · simp [Matrix.mulVec_diagonal, hi, Pi.single_apply]

theorem oslv_diag_det (j₀ : Fin m) (c : K) :
    (Matrix.diagonal (Function.update (1 : Fin m → K) j₀ c)).det = c := by
  rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

theorem oslv_diag_inv (j₀ : Fin m) {c : K} (hc : c ≠ 0) (x : Fin m → K) :
    (Matrix.diagonal (Function.update (1 : Fin m → K) j₀ c⁻¹) *ᵥ
      (Matrix.diagonal (Function.update (1 : Fin m → K) j₀ c) *ᵥ x)) = x := by
  funext i
  by_cases hi : i = j₀
  · subst hi; simp [Matrix.mulVec_diagonal, hc]
  · simp [Matrix.mulVec_diagonal, hi]

/-- Reduction of `l ∈ L` to the Levi element acting on the reduced triple. -/
theorem oslv_reduce_aux {M₀ : Matrix κ κ K} (j₀ : Fin m) {l : GL (OI m κ) K} (hl : l ∈ Lg m M₀) :
    ∃ (a₀ : GL (Fin m) K) (δ : K), δ ≠ 0 ∧ (a₀ : Matrix (Fin m) (Fin m) K).det = 1 ∧
      ∀ v, (dMat m κ a₀ : Matrix (OI m κ) (OI m κ) K) *ᵥ
        oslvLift j₀ (oslvLev δ (oslvBlkZ l)) v = (l : Matrix (OI m κ) (OI m κ) K) *ᵥ v := by
  set A := oslvBlkX l with hA
  set D := oslvBlkY l with hD
  have hAD := oslv_Lg_AD hl
  have hdet : A.det * D.det = 1 := by
    have := congrArg Matrix.det hAD
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hδ : A.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  set δ := A.det with hδdef
  set Δ' : Matrix (Fin m) (Fin m) K := Matrix.diagonal (Function.update (1 : Fin m → K) j₀ δ⁻¹)
    with hΔ'
  have hΔ'det : Δ'.det = δ⁻¹ := oslv_diag_det j₀ δ⁻¹
  have hdet1 : (A * Δ').det ≠ 0 := by
    rw [Matrix.det_mul, hΔ'det]; exact mul_ne_zero hδ (inv_ne_zero hδ)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (A * Δ') hdet1, δ, hδ, ?_, ?_⟩
  · show (A * Δ').det = 1
    rw [Matrix.det_mul, hΔ'det, mul_inv_cancel₀ hδ]
  · intro v
    set a₀ := Matrix.GeneralLinearGroup.mkOfDetNeZero (A * Δ') hdet1 with ha₀
    have ha₀val : (a₀ : Matrix (Fin m) (Fin m) K) = A * Δ' := rfl
    have hvx : vx (oslvLift j₀ (oslvLev δ (oslvBlkZ l)) v) =
        Matrix.diagonal (Function.update (1 : Fin m → K) j₀ δ) *ᵥ vx v := by
      rw [oslvLift_vx, oslv_diag_apply]
      simp [oslvLev, oslvRd, vx]
      ring_nf
    have hvy : vy (oslvLift j₀ (oslvLev δ (oslvBlkZ l)) v) = Δ' *ᵥ vy v := by
      rw [oslvLift_vy, hΔ', oslv_diag_apply]
      simp [oslvLev, oslvRd, vy]
      ring_nf
    have hvz : vz (oslvLift j₀ (oslvLev δ (oslvBlkZ l)) v) = oslvBlkZ l *ᵥ vz v := rfl
    have hYmat : ((a₀⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * Δ' = D := by
      have h1 : (a₀ : Matrix (Fin m) (Fin m) K)ᵀ * D = Δ' := by
        rw [ha₀val, Matrix.transpose_mul, hΔ', Matrix.diagonal_transpose, Matrix.mul_assoc, hAD,
          Matrix.mul_one]
      have h2 : ((a₀⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ *
          (a₀ : Matrix (Fin m) (Fin m) K)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      rw [← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [oslv_dMat_mulVec, oslv_Lg_mulVec hl, hvx, hvy, hvz, ha₀val]
    congr 1
    · rw [← Matrix.mulVec_mulVec, oslv_diag_inv j₀ hδ]
    · rw [Matrix.mulVec_mulVec, hYmat]

/-- **Reduction of the small Levi lemma** to a statement about the Levi element on the
reduced triple. -/
theorem oslv_reduce [Finite K] (M₀ : Matrix κ κ K) (hm : 3 ≤ m) {l : GL (OI m κ) K}
    (hl : l ∈ Lg m M₀) (hlΩ : l ∈ OmG m M₀)
    (core : ∀ (j₀ : Fin m) {L : GL (OI m κ) K}, L ∈ OmG m M₀ → ∀ {δ : K}, δ ≠ 0 →
      ∀ {H : Matrix κ κ K}, (∀ z, oslvQ M₀ (H *ᵥ z) = oslvQ M₀ z) →
      (∀ v, (L : Matrix (OI m κ) (OI m κ) K) *ᵥ v = oslvLift j₀ (oslvLev δ H) v) →
      ∃ u₁ ∈ Rp m M₀, ∃ u₂ ∈ Rm m M₀, ∃ u₃ ∈ Rp m M₀, ∃ u₄ ∈ Rm m M₀, ∃ u₅ ∈ Rp m M₀,
        L = u₁ * u₂ * u₃ * u₄ * u₅) :
    ∃ a₀ : GL (Fin m) K, (a₀ : Matrix (Fin m) (Fin m) K).det = 1 ∧
      ∃ u₁ ∈ Rp m M₀, ∃ u₂ ∈ Rm m M₀, ∃ u₃ ∈ Rp m M₀, ∃ u₄ ∈ Rm m M₀, ∃ u₅ ∈ Rp m M₀,
        l = dMat m κ a₀ * (u₁ * u₂ * u₃ * u₄ * u₅) := by
  set j₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨a₀, δ, hδ, hdet, hact⟩ := oslv_reduce_aux (M₀ := M₀) j₀ hl
  obtain ⟨hd, _⟩ := dMat_isCommProd (κ := κ) M₀ hm hdet
  have hLΩ : (dMat m κ a₀)⁻¹ * l ∈ OmG m M₀ := (OmG m M₀).mul_mem ((OmG m M₀).inv_mem hd) hlΩ
  have hLact : ∀ v, ((dMat m κ a₀)⁻¹ * l : GL (OI m κ) K) *ᵥ v =
      oslvLift j₀ (oslvLev δ (oslvBlkZ l)) v := by
    intro v
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← hact v, Matrix.mulVec_mulVec, Units.inv_mul,
      Matrix.one_mulVec]
  obtain ⟨u₁, h₁, u₂, h₂, u₃, h₃, u₄, h₄, u₅, h₅, hu⟩ :=
    core j₀ hLΩ hδ (oslv_Lg_isoZ hl) hLact
  refine ⟨a₀, hdet, u₁, h₁, u₂, h₂, u₃, h₃, u₄, h₄, u₅, h₅, ?_⟩
  rw [← hu]
  group

/-- **Small Levi lemma, `Ω_{2m+1}(q)`, `q` odd** (`κ = Unit`, `M₀ = (1)`). -/
theorem oslv_odd [Finite K] (h2 : (2 : K) ≠ 0) (hm : 3 ≤ m) {l : GL (OI m Unit) K}
    (hl : l ∈ Lg m (1 : Matrix Unit Unit K)) (hlΩ : l ∈ OmG m (1 : Matrix Unit Unit K)) :
    ∃ a₀ : GL (Fin m) K, (a₀ : Matrix (Fin m) (Fin m) K).det = 1 ∧
      ∃ u₁ ∈ Rp m (1 : Matrix Unit Unit K), ∃ u₂ ∈ Rm m (1 : Matrix Unit Unit K),
        ∃ u₃ ∈ Rp m (1 : Matrix Unit Unit K), ∃ u₄ ∈ Rm m (1 : Matrix Unit Unit K),
        ∃ u₅ ∈ Rp m (1 : Matrix Unit Unit K),
        l = dMat m Unit a₀ * (u₁ * u₂ * u₃ * u₄ * u₅) :=
  oslv_reduce _ hm hl hlΩ fun j₀ _ hL _ hδ _ hH hact => oslv_odd_core h2 j₀ hL hδ hH hact

/-- **Small Levi lemma, `Ω⁺_{2m+2}(q)`** (`κ = Fin 2`, `M₀ = [[0,1],[0,0]]`). -/
theorem oslv_plus [Finite K] (hm : 3 ≤ m) {l : GL (OI m (Fin 2)) K}
    (hl : l ∈ Lg m (oslvMP K)) (hlΩ : l ∈ OmG m (oslvMP K)) :
    ∃ a₀ : GL (Fin m) K, (a₀ : Matrix (Fin m) (Fin m) K).det = 1 ∧
      ∃ u₁ ∈ Rp m (oslvMP K), ∃ u₂ ∈ Rm m (oslvMP K), ∃ u₃ ∈ Rp m (oslvMP K),
        ∃ u₄ ∈ Rm m (oslvMP K), ∃ u₅ ∈ Rp m (oslvMP K),
        l = dMat m (Fin 2) a₀ * (u₁ * u₂ * u₃ * u₄ * u₅) :=
  oslv_reduce _ hm hl hlΩ fun j₀ _ hL _ hδ _ hH hact => oslv_plus_core j₀ hL hδ hH hact

/-- **Small Levi lemma, `Ω⁻_{2m+2}(q)`** (`κ = Fin 2`, `M₀ = [[1,b],[0,c]]`, anisotropic). -/
theorem oslv_minus [Finite K] {b c : K} (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hm : 3 ≤ m)
    {l : GL (OI m (Fin 2)) K}
    (hl : l ∈ Lg m (oslvMM b c)) (hlΩ : l ∈ OmG m (oslvMM b c)) :
    ∃ a₀ : GL (Fin m) K, (a₀ : Matrix (Fin m) (Fin m) K).det = 1 ∧
      ∃ u₁ ∈ Rp m (oslvMM b c), ∃ u₂ ∈ Rm m (oslvMM b c), ∃ u₃ ∈ Rp m (oslvMM b c),
        ∃ u₄ ∈ Rm m (oslvMM b c), ∃ u₅ ∈ Rp m (oslvMM b c),
        l = dMat m (Fin 2) a₀ * (u₁ * u₂ * u₃ * u₄ * u₅) :=
  oslv_reduce _ hm hl hlΩ fun j₀ _ hL _ hδ _ hH hact => oslv_minus_core hirr j₀ hL hδ hH hact

end NikolovSegal.Quasisimple.LargeField.O
