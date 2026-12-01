module

public import LeanEval.Ore.Lie.POmegaPlus.Piv.Eichler

/-!
# Transitivity of the isometry group on nonzero singular vectors (via Eichler maps)
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- `e₀ = e_{inl 0}`, `f₀ = e_{inr 0}` in the rank-`n+1` model. -/
@[expose] def e0 (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) → K := Pi.single (.inl 0) 1
@[expose] def f0 (n : ℕ) : Fin (n + 1) ⊕ Fin (n + 1) → K := Pi.single (.inr 0) 1

theorem Q_e0 : StatedQuadPlus (n + 1) K (e0 n) = 0 := quad_single_inl 0
theorem Q_f0 : StatedQuadPlus (n + 1) K (f0 n) = 0 := quad_single_inr 0

theorem Bp_e0_right (u : Fin (n + 1) ⊕ Fin (n + 1) → K) : Bp u (e0 n) = u (.inr 0) := Bp_single_inl u 0
theorem Bp_f0_right (u : Fin (n + 1) ⊕ Fin (n + 1) → K) : Bp u (f0 n) = u (.inl 0) := Bp_single_inr u 0
theorem Bp_e0_left (u : Fin (n + 1) ⊕ Fin (n + 1) → K) : Bp (e0 n) u = u (.inr 0) := by
  rw [Bp_comm]; exact Bp_e0_right u
theorem Bp_f0_left (u : Fin (n + 1) ⊕ Fin (n + 1) → K) : Bp (f0 n) u = u (.inl 0) := by
  rw [Bp_comm]; exact Bp_f0_right u

theorem Bp_e0_f0 : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (f0 n) = 1 := by
  rw [Bp_f0_right]; simp [e0]

/-- The swap of the coordinates `e₀ ↔ f₀`. -/
@[expose] def swp (n : ℕ) : Equiv.Perm (Fin (n + 1) ⊕ Fin (n + 1)) := Equiv.swap (.inl 0) (.inr 0)

/-- The permutation matrix of `swp`. -/
@[expose] def swpMat (n : ℕ) : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K :=
  (1 : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K).submatrix (swp n) id

theorem swpMat_mulVec (v : Fin (n + 1) ⊕ Fin (n + 1) → K) : swpMat n *ᵥ v = fun a => v (swp n a) := by
  ext a
  simp [swpMat, Matrix.mulVec, dotProduct, Matrix.one_apply]

theorem swp_swp (a : Fin (n + 1) ⊕ Fin (n + 1)) : swp n (swp n a) = a := Equiv.swap_apply_self _ _ _

theorem swpMat_mul_self : (swpMat n : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *
    swpMat n = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, swpMat_mulVec, swp_swp]

/-- The swap as an element of `GL`. -/
@[expose] noncomputable def swpGL (n : ℕ) : GL (Fin (n + 1) ⊕ Fin (n + 1)) K :=
  ⟨swpMat n, swpMat n, swpMat_mul_self, swpMat_mul_self⟩

theorem swpGL_mem : swpGL n ∈ isoGrp (StatedQuadPlus (n + 1) K) := by
  rw [mem_isoGrp_iff]
  intro v
  show StatedQuadPlus (n + 1) K (swpMat n *ᵥ v) = _
  rw [swpMat_mulVec]
  simp only [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : swp n (.inl 0) = .inr 0 := Equiv.swap_apply_left _ _
  have h2 : swp n (.inr 0) = .inl 0 := Equiv.swap_apply_right _ _
  have h3 : ∀ j : Fin n, swp n (.inl j.succ) = .inl j.succ := fun j =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have h4 : ∀ j : Fin n, swp n (.inr j.succ) = .inr j.succ := fun j =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  simp only [h1, h2, h3, h4]
  ring

/-- The torus element `e₀ ↦ u e₀`, `f₀ ↦ u⁻¹ f₀`. -/
@[expose] def diagT (u : Kˣ) : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K :=
  Matrix.diagonal fun a => if a = .inl 0 then (u : K) else if a = .inr 0 then ((u⁻¹ : Kˣ) : K) else 1

theorem diagT_mul (u : Kˣ) : (diagT u : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *
    diagT u⁻¹ = 1 := by
  simp only [diagT, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases hab : a = b
  · subst hab
    by_cases h1 : a = .inl 0
    · subst h1; simp
    · by_cases h2 : a = .inr 0
      · subst h2; simp
      · simp [h1, h2]
  · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

/-- Torus as an element of `GL`. -/
@[expose] noncomputable def diagTGL (u : Kˣ) : GL (Fin (n + 1) ⊕ Fin (n + 1)) K :=
  ⟨diagT u, diagT u⁻¹, diagT_mul u, by simpa using diagT_mul (n := n) (K := K) u⁻¹⟩

theorem diagTGL_mulVec (u : Kˣ) (v : Fin (n + 1) ⊕ Fin (n + 1) → K) :
    ((diagTGL u : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ v =
      fun a => (if a = .inl 0 then (u : K) else if a = .inr 0 then ((u⁻¹ : Kˣ) : K) else 1) * v a := by
  ext a
  simp [diagTGL, diagT, Matrix.mulVec_diagonal]

theorem diagTGL_mem (u : Kˣ) : diagTGL u ∈ isoGrp (StatedQuadPlus (n + 1) K) := by
  rw [mem_isoGrp_iff]
  intro v
  rw [diagTGL_mulVec]
  simp only [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [if_true, if_neg (show (Sum.inr 0 : Fin (n + 1) ⊕ Fin (n + 1)) ≠ .inl 0 by simp),
    if_true]
  have h3 : ∀ j : Fin n, (Sum.inl j.succ : Fin (n + 1) ⊕ Fin (n + 1)) ≠ .inl 0 := by simp
  have h4 : ∀ j : Fin n, (Sum.inr j.succ : Fin (n + 1) ⊕ Fin (n + 1)) ≠ .inl 0 := by simp
  have h5 : ∀ j : Fin n, (Sum.inl j.succ : Fin (n + 1) ⊕ Fin (n + 1)) ≠ .inr 0 := by simp
  have h6 : ∀ j : Fin n, (Sum.inr j.succ : Fin (n + 1) ⊕ Fin (n + 1)) ≠ .inr 0 := by simp
  simp only [h3, h4, h5, h6, if_false]
  have : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by simp
  have e : (u : K) * v (.inl 0) * (((u⁻¹ : Kˣ) : K) * v (.inr 0)) = v (.inl 0) * v (.inr 0) := by
    calc (u : K) * v (.inl 0) * (((u⁻¹ : Kˣ) : K) * v (.inr 0))
        = ((u : K) * ((u⁻¹ : Kˣ) : K)) * (v (.inl 0) * v (.inr 0)) := by ring
      _ = _ := by rw [this, one_mul]
  simp only [one_mul]
  rw [e]

theorem exists_mulVec_e0_of_ne (v : Fin (n + 1) ⊕ Fin (n + 1) → K) (hv : StatedQuadPlus (n + 1) K v = 0)
    (hx : v (.inl 0) ≠ 0) :
    ∃ k : GL (Fin (n + 1) ⊕ Fin (n + 1)) K, k ∈ isoGrp (StatedQuadPlus (n + 1) K) ∧
      (k : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ e0 n = v := by
  set x := v (.inl 0) with hxdef
  set v' : Fin (n + 1) ⊕ Fin (n + 1) → K := x⁻¹ • v with hv'
  have hQv' : StatedQuadPlus (n + 1) K v' = 0 := by rw [hv', quad_smul, hv, mul_zero]
  have hv'0 : v' (.inl 0) = 1 := by
    simp only [hv', Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hx
  set w : Fin (n + 1) ⊕ Fin (n + 1) → K := v' - e0 n with hw
  have hw0 : w (.inl 0) = 0 := by simp [hw, hv'0, e0]
  have hfw : Bp (f0 n) w = 0 := by rw [Bp_f0_left, hw0]
  have hQw : StatedQuadPlus (n + 1) K w = - v' (.inr 0) := by
    rw [hw, quad_sub_Bp, hQv', Q_e0, Bp_e0_right]; ring
  refine ⟨eichGL_plus (f0 n) w Q_f0 hfw * diagTGL (Units.mk0 x hx),
    (isoGrp _).mul_mem (eichGL_mem_plus _ _ _ _) (diagTGL_mem _), ?_⟩
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, diagTGL_mulVec, eichGL_mulVec_plus]
  have hdiag : (fun a => (if a = (Sum.inl 0 : Fin (n + 1) ⊕ Fin (n + 1)) then ((Units.mk0 x hx : Kˣ) : K)
      else if a = .inr 0 then (((Units.mk0 x hx)⁻¹ : Kˣ) : K) else 1) * e0 n a) = x • e0 n := by
    ext a
    by_cases h : a = .inl 0
    · subst h; simp [e0]
    · simp [e0, h, Pi.single_apply]
  rw [hdiag]
  have hsm : eichFun_plus (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) w (x • e0 n) =
      x • eichFun_plus (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) w (e0 n) := eichFun_smul_plus _ _ _ _
  rw [hsm]
  have hE : eichFun_plus (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) w (e0 n) = v' := by
    unfold eichFun_plus
    rw [Bp_e0_f0, Bp_e0_left, hQw]
    have hwy : w (.inr 0) = v' (.inr 0) := by simp [hw, e0]
    rw [hwy]
    have h2 : e0 n + w = v' := by rw [hw]; abel
    rw [← h2]; module
  rw [hE, hv', smul_smul, mul_inv_cancel₀ hx, one_smul]

theorem exists_mulVec_e0_of_ne_inr (v : Fin (n + 1) ⊕ Fin (n + 1) → K)
    (hv : StatedQuadPlus (n + 1) K v = 0) (hy : v (.inr 0) ≠ 0) :
    ∃ k : GL (Fin (n + 1) ⊕ Fin (n + 1)) K, k ∈ isoGrp (StatedQuadPlus (n + 1) K) ∧
      (k : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ e0 n = v := by
  have hv2 : StatedQuadPlus (n + 1) K (((swpGL n : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ v) = 0 := by
    rw [(mem_isoGrp_iff _ _).1 swpGL_mem v, hv]
  have hx2 : (((swpGL n : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ v) (.inl 0) ≠ 0 := by
    show (swpMat n *ᵥ v) (.inl 0) ≠ 0
    rw [swpMat_mulVec]
    simp only [swp, Equiv.swap_apply_left]
    exact hy
  obtain ⟨k, hk, hke⟩ := exists_mulVec_e0_of_ne _ hv2 hx2
  refine ⟨swpGL n * k, (isoGrp _).mul_mem swpGL_mem hk, ?_⟩
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, hke]
  show swpMat n *ᵥ (swpMat n *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, swpMat_mul_self, Matrix.one_mulVec]

theorem exists_mulVec_e0 (v : Fin (n + 1) ⊕ Fin (n + 1) → K) (hv : StatedQuadPlus (n + 1) K v = 0)
    (hv0 : v ≠ 0) :
    ∃ k : GL (Fin (n + 1) ⊕ Fin (n + 1)) K, k ∈ isoGrp (StatedQuadPlus (n + 1) K) ∧
      (k : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ e0 n = v := by
  by_cases hx : v (.inl 0) = 0
  swap
  · exact exists_mulVec_e0_of_ne v hv hx
  by_cases hy : v (.inr 0) = 0
  swap
  · exact exists_mulVec_e0_of_ne_inr v hv hy
  -- both vanish: move by `E(e₀, w')`
  obtain ⟨w', hw', hB⟩ : ∃ w' : Fin (n + 1) ⊕ Fin (n + 1) → K, w' (.inr 0) = 0 ∧ Bp v w' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv0
    funext a
    rcases a with i | i
    · by_cases hi : i = 0
      · subst hi; exact hx
      · have := hcon (Pi.single (.inr i) 1) (by simp [Pi.single_apply, Ne.symm hi])
        rwa [Bp_single_inr] at this
    · by_cases hi : i = 0
      · subst hi; exact hy
      · have := hcon (Pi.single (.inl i) 1) (by simp [Pi.single_apply])
        rwa [Bp_single_inl] at this
  have hew : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) w' = 0 := by rw [Bp_e0_left, hw']
  set E := eichGL_plus (e0 n) w' Q_e0 hew with hE
  have hEv : (E : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ v =
      v - Bp v w' • e0 n := by
    rw [hE, eichGL_mulVec_plus]
    unfold eichFun_plus
    rw [Bp_e0_right, hy]; simp
  have hQ2 : StatedQuadPlus (n + 1) K ((E : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ v) = 0 := by
    rw [(mem_isoGrp_iff _ _).1 (eichGL_mem_plus _ _ _ _) v, hv]
  have hx2 : ((E : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ v) (.inl 0) ≠ 0 := by
    rw [hEv]; simp [e0, hx, hB]
  obtain ⟨k, hk, hke⟩ := exists_mulVec_e0_of_ne _ hQ2 hx2
  refine ⟨E⁻¹ * k, (isoGrp _).mul_mem ((isoGrp _).inv_mem (eichGL_mem_plus _ _ _ _)) hk, ?_⟩
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, hke, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

end CFSG.LeanEval.Ore.Piv
