module

public import LeanEval.Ore.Lie.POmegaPlus.Piv.MinusStruct

/-!
# Step A: `c ≠ 0` ⟹ conjugating by `E(f₀, w)` destroys `G = −1`
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem quad_of_inl_zero {m : ℕ} (w : Fin m ⊕ Fin m → K) (h : ∀ l, w (.inl l) = 0) :
    StatedQuadPlus m K w = 0 := by
  simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, h]

theorem quad_of_inr_zero {m : ℕ} (w : Fin m ⊕ Fin m → K) (h : ∀ l, w (.inr l) = 0) :
    StatedQuadPlus m K w = 0 := by
  simp [StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, h]

/-- Existence of the auxiliary vectors `w, x` of Step A (coordinates of the sub-model). -/
theorem exists_wx (hn : 2 ≤ n) (c : Fin n ⊕ Fin n → K) (hc : c ≠ 0) :
    ∃ w x : Fin n ⊕ Fin n → K, StatedQuadPlus n K w = 0 ∧ Bp c w = 0 ∧ Bp x w = 0 ∧ Bp c x ≠ 0 ∧ w ≠ 0 := by
  have hex : ∃ a, c a ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  obtain ⟨a, ha⟩ := hex
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j : Fin n, i ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  rcases a with j | j
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ j := by
      by_cases h : i₀ = j
      · exact ⟨j₀, fun e => hij (h.trans e.symm)⟩
      · exact ⟨i₀, h⟩
    refine ⟨c (.inl j) • Pi.single (.inr i) 1 - c (.inl i) • Pi.single (.inr j) 1, Pi.single (.inr j) 1,
      ?_, ?_, ?_, ?_, ?_⟩
    · apply quad_of_inl_zero; intro l; simp [Pi.single_apply]
    · rw [Bp_sub_right, Bp_smul_right, Bp_smul_right, Bp_single_inr, Bp_single_inr]; ring
    · rw [Bp_comm, Bp_single_inr]; simp [Pi.single_apply]
    · rw [Bp_single_inr]; exact ha
    · intro h
      have := congrFun h (.inr i)
      simp [Pi.single_apply, hi, Ne.symm hi] at this
      exact ha this
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ j := by
      by_cases h : i₀ = j
      · exact ⟨j₀, fun e => hij (h.trans e.symm)⟩
      · exact ⟨i₀, h⟩
    refine ⟨c (.inr j) • Pi.single (.inl i) 1 - c (.inr i) • Pi.single (.inl j) 1, Pi.single (.inl j) 1,
      ?_, ?_, ?_, ?_, ?_⟩
    · apply quad_of_inr_zero; intro l; simp [Pi.single_apply]
    · rw [Bp_sub_right, Bp_smul_right, Bp_smul_right, Bp_single_inl, Bp_single_inl]; ring
    · rw [Bp_comm, Bp_single_inl]; simp [Pi.single_apply]
    · rw [Bp_single_inl]; exact ha
    · intro h
      have := congrFun h (.inl i)
      simp [Pi.single_apply, hi, Ne.symm hi] at this
      exact ha this

theorem glv_eich_f0 (w : Fin n ⊕ Fin n → K) (hf : Bp (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (mk n 0 0 w) = 0)
    (a b : K) (v : Fin n ⊕ Fin n → K) :
    glv (eichGL_plus (f0 n) (mk n 0 0 w) Q_f0 hf) (mk n a b v) =
      mk n a (b - Bp v w - StatedQuadPlus n K w * a) (v + a • w) := by
  unfold glv
  rw [eichGL_mulVec_plus, eich_f0_mk_plus]

theorem glv_eich_f0_inv (w : Fin n ⊕ Fin n → K) (hf : Bp (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (mk n 0 0 w) = 0)
    (a b : K) (v : Fin n ⊕ Fin n → K) :
    glv (eichGL_plus (f0 n) (mk n 0 0 w) Q_f0 hf)⁻¹ (mk n a b v) =
      mk n a (b + Bp v w - StatedQuadPlus n K w * a) (v - a • w) := by
  unfold glv
  rw [eichGL_inv_mulVec_plus]
  have : -(mk n (0 : K) 0 w) = mk n 0 0 (-w) := by rw [mk_neg]; simp
  rw [this, eich_f0_mk_plus]
  simp only [Bp_neg_right, quad_neg]
  congr 1
  · ring
  · rw [smul_neg, sub_eq_add_neg]

theorem stepA (hn : 2 ≤ n) (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hMi : M ∈ isoGrp (StatedQuadPlus (n + 1) K))
    (hp : (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1)
    (hG : schurP n (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) = (-1 : K) • 1)
    (hc : cvec M ≠ 0) :
    ∃ k ∈ isoGrp (StatedQuadPlus (n + 1) K),
      ((k * M * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1 ∧
      schurP n ((k * M * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) ≠ (-1 : K) • 1 := by
  obtain ⟨w, x, hQw, hcw, hxw, hcx, hw0⟩ := exists_wx hn (cvec M) hc
  obtain ⟨hm, hMx⟩ := minus_struct M hMi hp hG
  set c := cvec M with hcdef
  set m : K := (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inl 0) (.inr 0) with hmdef
  have hf := Bp_f0_mk00 (n := n) (K := K) w
  set r := eichGL_plus (f0 n) (mk n 0 0 w) Q_f0 hf with hr
  have hr_apply := glv_eich_f0 (n := n) (K := K) w hf
  have hri_apply := glv_eich_f0_inv (n := n) (K := K) w hf
  rw [← hr] at hr_apply hri_apply
  set M' : GL (Fin (n + 1) ⊕ Fin (n + 1)) K := r * M * r⁻¹ with hM'
  have e1 : glv r⁻¹ (mk n 0 1 0) = mk n 0 1 0 := by rw [hri_apply]; simp
  have e2 : glv r⁻¹ (mk n 0 0 x) = mk n 0 0 x := by rw [hri_apply]; simp [hxw]
  have hM'f : glv M' (mk n 0 1 0) = mk n m 1 (c + m • w) := by
    rw [hM', glv_mul, glv_mul, e1, glv_f0 M hp, hr_apply, hcw, hQw]
    congr 1
    ring
  set β : K := betaF M x with hβ
  have hM'x : glv M' (mk n 0 0 x) =
      mk n (Bp c x - StatedQuadPlus n K c * β) β (-x + β • c + (Bp c x - StatedQuadPlus n K c * β) • w) := by
    rw [hM', glv_mul, glv_mul, e2, hMx x, hr_apply]
    congr 1
    rw [Bp_add_left, Bp_neg_left, Bp_smul_left, hxw, hcw, hQw]
    ring
  have hp' : ((M' : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K)
      (.inr 0) (.inr 0) = 1 := by
    rw [pivot_eq, mk_f0, hM'f, mk_inr0]
  refine ⟨r, eichGL_mem_plus _ _ _ _, hp', ?_⟩
  intro hcon
  obtain ⟨h1, -⟩ := schur_key n (M' : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) hp' x
  have hext : (M' : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ extV n x =
      glv M' (mk n 0 0 x) := by rw [mk_extV]; rfl
  have hsing : (M' : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ
      (Pi.single (.inr 0) 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = glv M' (mk n 0 1 0) := by
    rw [← mk_f0]; rfl
  have hw_zero : ∀ i, Bp c x * w i = 0 := by
    intro i
    have key := h1 i
    rw [hcon] at key
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, hext, hsing, hM'x, hM'f,
      mk_inr0] at key
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at key
    rw [mk_eps, mk_eps, hm] at key
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at key
    linear_combination key
  apply hw0
  funext i
  have := hw_zero i
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hcx
  · exact h

end CFSG.LeanEval.Ore.Piv
