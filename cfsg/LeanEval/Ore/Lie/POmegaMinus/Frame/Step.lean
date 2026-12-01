module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.Span2
public import LeanEval.Ore.Lie.POmegaPlus.Peel.DetSchur

/-!
# `FrameCond` and the `E`-block for `zlow · emb G · zup` with the standard frame
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

/-- `FrameCond` for the standard frame, written with `act`. -/
theorem frameCond_one_iff (b c : K) (g : GL (Idx m) K) :
    FrameCond b c g 1 ↔
      (Matrix.of fun i j : Fin m => Bf b c (act g (Pi.single (.inl i) 1))
        (Pi.single (.inr (.inl j)) 1)).det ≠ 0 ∧
      ∀ a : Fin 2, act g (Pi.single (.inr (.inr a)) 1) - Pi.single (.inr (.inr a)) 1 ∈
        Submodule.span K (Set.range (fun i : Fin m => act g (Pi.single (.inl i) 1)) ∪
          Set.range (fun j : Fin m => (Pi.single (.inr (.inl j)) 1 : Idx m → K))) := by
  unfold FrameCond
  simp only [col_one, polar_eq_Bf]
  refine and_congr Iff.rfl (forall_congr' fun a => ?_)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rfl

theorem frameCond_step (b c : K) {G : GL (Idx m) K} (w₁ w₂ : Idx (m + 1) → K)
    (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0) (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0)
    (h : FrameCond b c G 1) :
    FrameCond b c (zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂) 1 := by
  rw [frameCond_one_iff] at h ⊢
  exact ⟨by rw [gram_det]; exact h.1, span_step b c G w₁ w₂ h₁ h₂ h.2⟩

theorem act_zlow_apply (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0)
    (y : Idx (m + 1) → K) (i : Fin (m + 1)) :
    act (zlow b c w hw) y (.inl i) = y (.inl i) + y (.inl 0) * w (.inl i) := by
  unfold zlow
  rw [act_eichGL]
  unfold eichFun
  rw [Bf_F0_right]
  simp [F0, Pi.single_apply]

theorem mat_apply_ev (g : GL (Idx m) K) (p : Idx m) (j : Idx m) :
    (g : Matrix (Idx m) (Idx m) K) p j = act g (Pi.single j 1) p := by
  simp [act, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem tEE_entry (b c : K) (G : GL (Idx m) K) (w₁ w₂ : Idx (m + 1) → K)
    (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0) (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0)
    (i j : Fin (m + 1)) :
    act (zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂) (Pi.single (.inl j) 1) (.inl i) =
      act (embGL0 m K G) (Pi.single (.inl j) 1) (.inl i) - Bf b c (Pi.single (.inl j) 1) w₂ *
        (if i = 0 then 1 else 0) +
      ((if j = 0 then 1 else 0) - Bf b c (Pi.single (.inl j) 1) w₂) * w₁ (.inl i) := by
  rw [act_mul, act_mul, act_zup_ev, act_sub, act_smul, emb0_fix_E0, act_zlow_apply]
  have e0 : act (embGL0 m K G) (Pi.single (.inl j) 1) (.inl 0) = if j = 0 then 1 else 0 := by
    rw [act_emb0_e0]; simp [Pi.single_apply, eq_comm]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e0]
  simp [E0, Pi.single_apply, eq_comm]

theorem X_succ_succ (G : GL (Idx m) K) (i j : Fin m) :
    act (embGL0 m K G) (Pi.single (.inl j.succ) 1) (.inl i.succ) =
      act G (Pi.single (.inl j) 1) (.inl i) := by
  have := congrFun (restr_act_emb0 G (Pi.single (.inl j.succ) 1)) (.inl i)
  simp only [restr] at this
  rw [restr_ev_succ] at this
  exact this

/-- The `E`-block of `zlow · emb G · zup` has the same determinant as that of `G`. -/
theorem tEE_det_step (b c : K) (G : GL (Idx m) K) (w₁ w₂ : Idx (m + 1) → K)
    (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0) (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0) :
    (tEE (((zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂ : GL (Idx (m + 1)) K) :
      Matrix (Idx (m + 1)) (Idx (m + 1)) K))).det = (tEE (G : Matrix (Idx m) (Idx m) K)).det ∧
    (tEE (((zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂ : GL (Idx (m + 1)) K) :
      Matrix (Idx (m + 1)) (Idx (m + 1)) K)) 0 0 = 1) := by
  have hc0 : Bf b c (Pi.single (.inl 0) (1 : K) : Idx (m + 1) → K) w₂ = 0 := by
    have : (Pi.single (.inl 0) 1 : Idx (m + 1) → K) = E0 m := rfl
    rw [this, Bf_comm, Bf_E0_right]; exact h₂.2
  have ent : ∀ i j : Fin (m + 1), tEE (((zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂ :
      GL (Idx (m + 1)) K) : Matrix (Idx (m + 1)) (Idx (m + 1)) K)) i j =
      act (zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂) (Pi.single (.inl j) 1) (.inl i) :=
    fun i j => by simp only [tEE, Matrix.of_apply]; exact mat_apply_ev _ _ _
  have h00 : tEE (((zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂ : GL (Idx (m + 1)) K) :
      Matrix (Idx (m + 1)) (Idx (m + 1)) K)) 0 0 = 1 := by
    rw [ent, tEE_entry, hc0]
    have : (Pi.single (.inl 0) 1 : Idx (m + 1) → K) = E0 m := rfl
    rw [this, emb0_fix_E0, h₁.1]; simp [E0]
  refine ⟨?_, h00⟩
  rw [det_schur_fin m _ h00]
  congr 1
  ext i j
  simp only [Matrix.of_apply, ent, tEE_entry, X_succ_succ, hc0, Fin.succ_ne_zero, if_false, if_true,
    tEE, mat_apply_ev]
  have e1 : act (embGL0 m K G) (Pi.single (.inl 0) 1) (.inl i.succ) = 0 := by
    have : (Pi.single (.inl 0) 1 : Idx (m + 1) → K) = E0 m := rfl
    rw [this, emb0_fix_E0]; simp [E0]
  have e2 : act (embGL0 m K G) (Pi.single (.inl j.succ) 1) (.inl 0) = 0 := by
    rw [act_emb0_e0]; simp
  simp only [e1, e2, h₁.1, hc0]
  simp
  ring

end CFSG.LeanEval.Ore.OmegaMinus
