module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Levi.Coord
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Radical

/-!
# Decomposition of the Levi factor (node `wOm-levi`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om.Levi

open Matrix CFSG.Open

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem Pf_invariant (M₀ : Matrix κ κ K) {g : GL (OI m κ) K} (hg : g ∈ OG m M₀)
    (v w : OI m κ → K) :
    Pf M₀ ((g : Matrix (OI m κ) (OI m κ) K) *ᵥ v) ((g : Matrix (OI m κ) (OI m κ) K) *ᵥ w) =
      Pf M₀ v w := by
  have h1 := Qf_add M₀ v w
  have h2 := Qf_add M₀ ((g : Matrix (OI m κ) (OI m κ) K) *ᵥ v)
    ((g : Matrix (OI m κ) (OI m κ) K) *ᵥ w)
  rw [← Matrix.mulVec_add, mem_OG.mp hg, mem_OG.mp hg v, mem_OG.mp hg w] at h2
  linear_combination h1 - h2

theorem Pf_smul_left (M₀ : Matrix κ κ K) (c : K) (v w : OI m κ → K) :
    Pf M₀ (c • v) w = c * Pf M₀ v w := by
  have h : ∀ (a b : Fin m → K), (c • a) ⬝ᵥ b = c * (a ⬝ᵥ b) := fun a b => smul_dotProduct c a b
  have hx : vx (c • v) = c • vx v := rfl
  have hz : vz (c • v) = c • vz v := rfl
  have hy : vy (c • v) = c • vy v := rfl
  simp only [Pf, hx, hy, hz, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Core computation: a block diagonal isometry whose `X`-block is diagonal, with entries `1`
except at `i0`, fixes every vector vanishing at `e_{i0}`, `f_{i0}` and on `V₀`. -/
theorem core_fix (M₀ : Matrix κ κ K) {g : GL (OI m κ) K} (hg : g ∈ OG m M₀)
    (hbd : ∀ i j, rk i ≠ rk j → (g : Matrix (OI m κ) (OI m κ) K) i j = 0)
    (e' : Fin m → K) (he' : ∀ i, e' i ≠ 0) (i0 : Fin m) (he0 : ∀ i, i ≠ i0 → e' i = 1)
    (hX : ∀ i j, (g : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inl j)) =
      if i = j then e' i else 0)
    (r : OI m κ → K) (hr1 : vx r i0 = 0) (hr2 : vy r i0 = 0) (hr3 : vz r = 0) :
    (g : Matrix (OI m κ) (OI m κ) K) *ᵥ r = r := by
  set G := (g : Matrix (OI m κ) (OI m κ) K) with hG
  have colX : ∀ (idx j : OI m κ), (G *ᵥ (Pi.single j (1 : K) : OI m κ → K)) idx = G idx j := by
    intro idx j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have c1 : ∀ i, G *ᵥ (ex i : OI m κ → K) = e' i • ex i := by
    intro i
    funext idx
    rw [ex, colX]
    rcases idx with (j | z) | y
    · rw [hX]
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_apply, h]
    · rw [hbd _ _ (by simp [rk])]
      simp [Pi.single_apply]
    · rw [hbd _ _ (by simp [rk])]
      simp [Pi.single_apply]
  have c2 : ∀ k, k ≠ i0 → ∀ i, G (.inr i) (.inr k) = if i = k then 1 else 0 := by
    intro k hk i
    have hP := Pf_invariant M₀ hg (ex i : OI m κ → K) (ey k)
    rw [← hG, c1, Pf_smul_left, Pf_ex, Pf_ex] at hP
    have h1 : vy (G *ᵥ (ey k : OI m κ → K)) i = G (.inr i) (.inr k) := by
      show (G *ᵥ (Pi.single (.inr k) (1 : K) : OI m κ → K)) (.inr i) = _
      exact colX _ _
    have h2 : vy (ey k : OI m κ → K) i = if i = k then 1 else 0 := by
      simp [ey, vy, Pi.single_apply]
    rw [h1, h2] at hP
    by_cases hi : i = i0
    · have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [if_neg hik] at hP ⊢
      rcases mul_eq_zero.mp hP with h | h
      · exact absurd h (he' i)
      · exact h
    · rw [he0 i hi, one_mul] at hP
      exact hP
  have col : ∀ (j idx : OI m κ), (j ≠ .inl (.inl i0)) → (j ≠ .inr i0) →
      (∀ z, j ≠ .inl (.inr z)) → G idx j = (1 : Matrix (OI m κ) (OI m κ) K) idx j := by
    intro j idx h1 h2 h3
    rcases j with (j | z) | y
    · have hj : j ≠ i0 := fun h => h1 (h ▸ rfl)
      rcases idx with (i | z) | y
      · rw [hX]
        by_cases h : i = j
        · subst h; simp [he0 i hj]
        · simp [h, Matrix.one_apply_ne (fun h' => h (Sum.inl.inj (Sum.inl.inj h')))]
      · rw [hbd _ _ (by simp [rk])]; simp
      · rw [hbd _ _ (by simp [rk])]; simp
    · exact absurd rfl (h3 z)
    · have hy : y ≠ i0 := fun h => h2 (h ▸ rfl)
      rcases idx with (i | z) | i
      · rw [hbd _ _ (by simp [rk])]; simp
      · rw [hbd _ _ (by simp [rk])]; simp
      · rw [c2 y hy i]
        by_cases h : i = y
        · subst h; simp
        · simp [h, Matrix.one_apply_ne (fun h' => h (Sum.inr.inj h'))]
  funext idx
  rw [Matrix.mulVec, dotProduct]
  have : ∀ j, G idx j * r j = (1 : Matrix (OI m κ) (OI m κ) K) idx j * r j := by
    intro j
    by_cases hj : j = .inl (.inl i0) ∨ j = .inr i0 ∨ ∃ z, j = .inl (.inr z)
    · have : r j = 0 := by
        rcases hj with rfl | rfl | ⟨z, rfl⟩
        · exact hr1
        · exact hr2
        · exact congrFun hr3 z
      rw [this, mul_zero, mul_zero]
    · push Not at hj
      rw [col j idx hj.1 hj.2.1 hj.2.2]
  rw [Finset.sum_congr rfl (fun j _ => this j)]
  have := congrFun (Matrix.one_mulVec r) idx
  rw [Matrix.mulVec, dotProduct] at this
  exact this


theorem Xblk_mul (P R : Matrix (OI m κ) (OI m κ) K)
    (hP : ∀ i j, rk i ≠ rk j → P i j = 0) (i j : Fin m) :
    (P * R) (.inl (.inl i)) (.inl (.inl j)) =
      ∑ k : Fin m, P (.inl (.inl i)) (.inl (.inl k)) * R (.inl (.inl k)) (.inl (.inl j)) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h2 : ∑ z : κ, P (.inl (.inl i)) (.inl (.inr z)) * R (.inl (.inr z)) (.inl (.inl j)) = 0 :=
    Finset.sum_eq_zero fun z _ => by rw [hP _ _ (by simp [rk]), zero_mul]
  have h3 : ∑ y : Fin m, P (.inl (.inl i)) (.inr y) * R (.inr y) (.inl (.inl j)) = 0 :=
    Finset.sum_eq_zero fun z _ => by rw [hP _ _ (by simp [rk]), zero_mul]
  rw [h2, h3, add_zero, add_zero]

theorem dMat_XX (a : GL (Fin m) K) (i j : Fin m) :
    (dMat m κ a : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inl j)) =
      (a : Matrix (Fin m) (Fin m) K) i j := by
  simp [dMat]

/-- The element `i0 = 0`. -/
@[expose] def i0 (hm : 3 ≤ m) : Fin m := ⟨0, by omega⟩

theorem lg_decomp (M₀ : Matrix κ κ K) (hm : 3 ≤ m) {l : GL (OI m κ) K} (hl : l ∈ Lg m M₀) :
    ∃ a₀ : GL (Fin m) K, (a₀ : Matrix (Fin m) (Fin m) K).det = 1 ∧
      ∀ r : OI m κ → K, vx r (i0 hm) = 0 → vy r (i0 hm) = 0 → vz r = 0 →
        (((dMat m κ a₀)⁻¹ * l : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ r = r := by
  classical
  have hL : ∀ i j, rk i ≠ rk j → (l : Matrix (OI m κ) (OI m κ) K) i j = 0 :=
    fun i j h => Lg_blockdiag hl h
  have hLi : ∀ i j, rk i ≠ rk j → ((l⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) i j = 0 :=
    fun i j h => Lg_blockdiag ((Lg m M₀).inv_mem hl) h
  let A : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => (l : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inl j))
  let A' : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j =>
      ((l⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inl j))
  have hAA' : A * A' = 1 := by
    ext i j
    have h := congrFun (congrFun (Units.mul_inv l) (.inl (.inl i))) (.inl (.inl j))
    rw [Xblk_mul _ _ hL] at h
    simpa [Matrix.mul_apply, A, A', Matrix.one_apply] using h
  have hA'A : A' * A = 1 := by
    ext i j
    have h := congrFun (congrFun (Units.inv_mul l) (.inl (.inl i))) (.inl (.inl j))
    rw [Xblk_mul _ _ hLi] at h
    simpa [Matrix.mul_apply, A, A', Matrix.one_apply] using h
  let a : GL (Fin m) K := ⟨A, A', hAA', hA'A⟩
  have hD : A.det ≠ 0 := by
    have := congrArg Matrix.det hAA'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  let e : Fin m → K := fun i => if i = i0 hm then A.det⁻¹ else 1
  let e' : Fin m → K := fun i => if i = i0 hm then A.det else 1
  have hee : ∀ i, e i * e' i = 1 := by
    intro i
    by_cases h : i = i0 hm
    · simp [e, e', h, hD]
    · simp [e, e', h]
  have hee' : ∀ i, e' i * e i = 1 := fun i => by rw [mul_comm]; exact hee i
  let sg : GL (Fin m) K := ⟨Matrix.diagonal e, Matrix.diagonal e', by
      rw [Matrix.diagonal_mul_diagonal]; simp [hee], by
      rw [Matrix.diagonal_mul_diagonal]; simp [hee']⟩
  refine ⟨a * sg, ?_, ?_⟩
  · rw [Units.val_mul, Matrix.det_mul]
    show A.det * (Matrix.diagonal e).det = 1
    rw [Matrix.det_diagonal]
    simp [e, hD]
  · intro r hr1 hr2 hr3
    have hgL : (dMat m κ (a * sg))⁻¹ * l ∈ Lg m M₀ :=
      (Lg m M₀).mul_mem ((Lg m M₀).inv_mem (dMat_mem_Lg M₀ _)) hl
    have hg : ((dMat m κ (a * sg))⁻¹ * l : GL (OI m κ) K) ∈ OG m M₀ := hgL.1.1
    have hbd : ∀ i j, rk i ≠ rk j →
        (((dMat m κ (a * sg))⁻¹ * l : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) i j = 0 :=
      fun i j h => Lg_blockdiag hgL h
    refine core_fix M₀ hg hbd e' (fun i => by by_cases h : i = i0 hm <;> simp [e', h, hD])
      (i0 hm) (fun i hi => by simp [e', hi]) ?_ r hr1 hr2 hr3
    intro i j
    rw [Units.val_mul, Xblk_mul _ _ (fun i j h => by
      have := Lg_blockdiag ((Lg m M₀).inv_mem (dMat_mem_Lg M₀ (a * sg))) h
      exact this)]
    rw [dMat_inv]
    simp only [dMat_XX]
    have : ∀ k : Fin m, ((a * sg)⁻¹ : GL (Fin m) K).val i k * (l : Matrix (OI m κ) (OI m κ) K) (.inl (.inl k)) (.inl (.inl j))
        = ((a * sg)⁻¹ : GL (Fin m) K).val i k * (a : Matrix (Fin m) (Fin m) K) k j := fun k => rfl
    simp only [this]
    rw [← Matrix.mul_apply, ← Units.val_mul]
    have hh : (a * sg)⁻¹ * a = sg⁻¹ := by simp [_root_.mul_inv_rev, mul_assoc]
    rw [hh]
    show (Matrix.diagonal e') i j = _
    simp [Matrix.diagonal_apply]

end NikolovSegal.Quasisimple.Width.Om.Levi
