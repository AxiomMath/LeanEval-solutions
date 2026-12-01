module

public import LeanEval.Ore.Lie.POmegaPlus.Piv.NonEigen

/-!
# Stage 1 of the pivot lemma: a conjugate with `M(f₀,f₀) = 1`
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- Swap `inl i ↔ inr i`. -/
@[expose] def dualIx : Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 1) ⊕ Fin (n + 1)
  | .inl i => .inr i
  | .inr i => .inl i

theorem dualIx_dualIx (a : Fin (n + 1) ⊕ Fin (n + 1)) : dualIx (dualIx a) = a := by
  rcases a with i | i <;> rfl

theorem Bp_single_right (u : Fin (n + 1) ⊕ Fin (n + 1) → K) (b : Fin (n + 1) ⊕ Fin (n + 1)) :
    Bp u (Pi.single b 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = u (dualIx b) := by
  rcases b with i | i
  · exact Bp_single_inl u i
  · exact Bp_single_inr u i

theorem Bp_single_left (u : Fin (n + 1) ⊕ Fin (n + 1) → K) (b : Fin (n + 1) ⊕ Fin (n + 1)) :
    Bp (Pi.single b 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) u = u (dualIx b) := by
  rw [Bp_comm]; exact Bp_single_right u b

theorem quad_single (b : Fin (n + 1) ⊕ Fin (n + 1)) :
    StatedQuadPlus (n + 1) K (Pi.single b 1 : Fin (n + 1) ⊕ Fin (n + 1) → K) = 0 := by
  rcases b with i | i
  · exact quad_single_inl i
  · exact quad_single_inr i

/-- `Good M`: `M⁻¹ e₀` has a nonzero coordinate outside `{e₀, f₀}`. -/
def Good (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) : Prop :=
  ∃ a : Fin (n + 1) ⊕ Fin (n + 1), a ≠ .inl 0 ∧ a ≠ .inr 0 ∧
    (((M⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
      Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ e0 n) a ≠ 0

theorem eichFun_e0_fixed_plus (w : Fin (n + 1) ⊕ Fin (n + 1) → K) (hew : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) w = 0) :
    eichFun_plus (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) w (e0 n) = e0 n := by
  unfold eichFun_plus
  have h1 : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (e0 n) = 0 := by rw [Bp_e0_right]; simp [e0]
  rw [h1, hew]; simp

theorem exists_good_conj (hn : 1 ≤ n) (g : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hg : g ∉ StatedScalars (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    ∃ k ∈ isoGrp (StatedQuadPlus (n + 1) K), Good (k * g * k⁻¹) := by
  have hginv : g⁻¹ ∉ StatedScalars (Fin (n + 1) ⊕ Fin (n + 1)) K := fun h =>
    hg (by simpa using (StatedScalars (Fin (n + 1) ⊕ Fin (n + 1)) K).inv_mem h)
  obtain ⟨u, hu, hu0, hne⟩ := exists_nonEigen hn g⁻¹ hginv
  obtain ⟨k', hk', hk'e⟩ := exists_mulVec_e0 u hu hu0
  have hk'e' : glv k' (e0 n) = u := hk'e
  -- y = (k'⁻¹ g k')⁻¹ e₀ = k'⁻¹ (g⁻¹ u)
  set y : Fin (n + 1) ⊕ Fin (n + 1) → K := glv ((k'⁻¹ * g * k'⁻¹⁻¹)⁻¹) (e0 n) with hy
  have hyk : glv k' y = glv g⁻¹ u := by
    rw [hy]
    have : (k'⁻¹ * g * k'⁻¹⁻¹)⁻¹ = k'⁻¹ * g⁻¹ * k' := by group
    rw [this, glv_mul, glv_mul, hk'e']
    exact glv_glv_inv _ _
  have hnot : ∀ c : K, y ≠ c • e0 n := by
    intro c hc
    apply hne c
    have : glv k' y = c • u := by rw [hc, glv_smul, hk'e']
    rw [hyk] at this
    exact this
  have hk₁ : k'⁻¹ ∈ isoGrp (StatedQuadPlus (n + 1) K) := (isoGrp _).inv_mem hk'
  by_cases hex : ∃ b : Fin (n + 1) ⊕ Fin (n + 1), b ≠ .inl 0 ∧ b ≠ .inr 0 ∧ y b ≠ 0
  · obtain ⟨b, hb0, hb1, hby⟩ := hex
    exact ⟨k'⁻¹, hk₁, b, hb0, hb1, hby⟩
  · push Not at hex
    have hyf : y (.inr 0) ≠ 0 := by
      intro h0
      apply hnot (y (.inl 0))
      funext b
      by_cases hb : b = .inl 0
      · subst hb; simp [e0]
      · by_cases hb' : b = .inr 0
        · subst hb'; simp [e0, h0]
        · simp [e0, hex b hb hb', Pi.single_apply, hb, hb']
    set w₀ : Fin (n + 1) ⊕ Fin (n + 1) → K := Pi.single (Sum.inl 1) 1 with hw₀
    have hew : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) w₀ = 0 := by
      rw [Bp_e0_left, hw₀]; simp [Pi.single_apply]
    have hew' : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (-w₀) = 0 := by rw [Bp_neg_right, hew, neg_zero]
    have h1 : (1 : Fin (n + 1)) ≠ 0 := by
      intro e
      have := congrArg Fin.val e
      simp at this; omega
    refine ⟨eichGL_plus (e0 n) w₀ Q_e0 hew * k'⁻¹, (isoGrp _).mul_mem (eichGL_mem_plus _ _ _ _) hk₁, ?_⟩
    refine ⟨.inl 1, by simpa using h1, by simp, ?_⟩
    have hinv : ((eichGL_plus (e0 n) w₀ Q_e0 hew * k'⁻¹) * g * (eichGL_plus (e0 n) w₀ Q_e0 hew * k'⁻¹)⁻¹)⁻¹ =
        eichGL_plus (e0 n) w₀ Q_e0 hew * (k'⁻¹ * g * k'⁻¹⁻¹)⁻¹ * (eichGL_plus (e0 n) w₀ Q_e0 hew)⁻¹ := by group
    show glv (((eichGL_plus (e0 n) w₀ Q_e0 hew * k'⁻¹) * g * (eichGL_plus (e0 n) w₀ Q_e0 hew * k'⁻¹)⁻¹)⁻¹) (e0 n) (.inl 1) ≠ 0
    rw [hinv, glv_mul, glv_mul]
    have hr : glv (eichGL_plus (e0 n) w₀ Q_e0 hew)⁻¹ (e0 n) = e0 n := by
      show (((eichGL_plus (e0 n) w₀ Q_e0 hew)⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) : Matrix _ _ K) *ᵥ e0 n = e0 n
      rw [eichGL_inv_mulVec_plus]; exact eichFun_e0_fixed_plus _ hew'
    rw [hr, ← hy]
    show ((eichGL_plus (e0 n) w₀ Q_e0 hew : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) *ᵥ y) (.inl 1) ≠ 0
    rw [eichGL_mulVec_plus]
    unfold eichFun_plus
    have hy1 : y (.inl 1) = 0 := hex (.inl 1) (by simpa using h1) (by simp)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Bp_e0_right, hy1, hw₀]
    have hne10 : (Sum.inl 1 : Fin (n + 1) ⊕ Fin (n + 1)) ≠ .inl 0 := by simpa using h1
    simp [e0, Pi.single_apply, hne10, hyf]

/-- The pivot entry. -/
theorem pivot_eq (M : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    (M : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) =
      glv M (f0 n) (.inr 0) :=
  (glv_coord M (.inr 0) (.inr 0)).symm

theorem Bp_f0_e0_neg (w : Fin (n + 1) ⊕ Fin (n + 1) → K) : Bp (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (-w) = -(w (.inl 0)) := by
  rw [Bp_neg_right, Bp_f0_left]

theorem exists_pivot_one (hn : 1 ≤ n) (g : GL (Fin (n + 1) ⊕ Fin (n + 1)) K)
    (hgi : g ∈ isoGrp (StatedQuadPlus (n + 1) K))
    (hg : g ∉ StatedScalars (Fin (n + 1) ⊕ Fin (n + 1)) K) :
    ∃ k ∈ isoGrp (StatedQuadPlus (n + 1) K),
      ((k * g * k⁻¹ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K) :
        Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) = 1 := by
  obtain ⟨k₀, hk₀, a, ha0, ha1, hρ⟩ := exists_good_conj hn g hg
  set M₀ : GL (Fin (n + 1) ⊕ Fin (n + 1)) K := k₀ * g * k₀⁻¹ with hM₀
  have hM₀iso : M₀ ∈ isoGrp (StatedQuadPlus (n + 1) K) :=
    (isoGrp _).mul_mem ((isoGrp _).mul_mem hk₀ hgi) ((isoGrp _).inv_mem hk₀)
  set ρ : K := glv M₀⁻¹ (e0 n) a with hρdef
  have hρ' : ρ ≠ 0 := hρ
  set p₀ : K := (M₀ : Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) K) (.inr 0) (.inr 0) with hp₀
  set a' := dualIx a with ha'
  have ha'0 : a' ≠ .inl 0 := by
    intro h
    apply ha1
    have := congrArg dualIx h
    rw [ha', dualIx_dualIx] at this
    exact this
  have ha'1 : a' ≠ .inr 0 := by
    intro h
    apply ha0
    have := congrArg dualIx h
    rw [ha', dualIx_dualIx] at this
    exact this
  set t : K := (p₀ - 1) / ρ with ht
  set w : Fin (n + 1) ⊕ Fin (n + 1) → K := t • Pi.single a' 1 with hw
  have hQw : StatedQuadPlus (n + 1) K w = 0 := by rw [hw, quad_smul, quad_single, mul_zero]
  have hw0 : w (.inl 0) = 0 := by simp [hw, Pi.single_apply, Ne.symm ha'0]
  have hw1 : w (.inr 0) = 0 := by simp [hw, Pi.single_apply, Ne.symm ha'1]
  have hew : Bp (e0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) w = 0 := by rw [Bp_e0_left, hw1]
  refine ⟨eichGL_plus (e0 n) w Q_e0 hew * k₀, (isoGrp _).mul_mem (eichGL_mem_plus _ _ _ _) hk₀, ?_⟩
  have hconj : eichGL_plus (e0 n) w Q_e0 hew * k₀ * g * (eichGL_plus (e0 n) w Q_e0 hew * k₀)⁻¹ =
      eichGL_plus (e0 n) w Q_e0 hew * M₀ * (eichGL_plus (e0 n) w Q_e0 hew)⁻¹ := by rw [hM₀]; group
  rw [hconj, pivot_eq]
  -- r⁻¹ f₀ = f₀ - w
  have hr : glv (eichGL_plus (e0 n) w Q_e0 hew)⁻¹ (f0 n) = f0 n - w := by
    unfold glv
    rw [eichGL_inv_mulVec_plus]
    unfold eichFun_plus
    rw [Bp_e0_right, Bp_f0_e0_neg, hw0, quad_neg, hQw]
    have : (f0 n : Fin (n + 1) ⊕ Fin (n + 1) → K) (.inr 0) = 1 := by simp [f0]
    rw [this]; module
  rw [glv_mul, glv_mul, hr]
  -- coordinate `inr 0` of `r y` is that of `y`
  have hcoord : ∀ y : Fin (n + 1) ⊕ Fin (n + 1) → K,
      glv (eichGL_plus (e0 n) w Q_e0 hew) y (.inr 0) = y (.inr 0) := by
    intro y
    unfold glv
    rw [eichGL_mulVec_plus]
    unfold eichFun_plus
    simp [hw1, e0, Pi.single_apply]
  rw [hcoord, glv_sub]
  have hMw : glv M₀ w (.inr 0) = t * ρ := by
    rw [hw, glv_smul]
    show t * glv M₀ (Pi.single a' 1) (.inr 0) = _
    congr 1
    have h1 : glv M₀ (Pi.single a' 1) (.inr 0) = Bp (glv M₀ (Pi.single a' 1)) (e0 n) := by
      rw [Bp_e0_right]
    have h2 : Bp (glv M₀ (Pi.single a' 1)) (e0 n) = Bp (Pi.single a' 1) (glv M₀⁻¹ (e0 n)) := by
      conv_lhs => rw [← glv_glv_inv M₀ (e0 n)]
      exact Bp_glv hM₀iso _ _
    rw [h1, h2, Bp_single_left, ha', dualIx_dualIx]
  have hf : glv M₀ (f0 n) (.inr 0) = p₀ := (pivot_eq M₀).symm
  simp only [Pi.sub_apply]
  rw [hMw, hf, ht]
  field_simp
  ring

end CFSG.LeanEval.Ore.Piv
