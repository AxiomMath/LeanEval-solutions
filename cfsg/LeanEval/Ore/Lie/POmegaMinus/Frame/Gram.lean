module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.Coords
public import LeanEval.Ore.Lie.POmegaPlus.Peel.DetSchur

/-!
# The Gram determinant of `zlow · emb G · zup` against the standard frame

`det (B(g e_i, f_j)) = det (B(G e_i, f_j))` for `g = E(f₀,w₁) · emb G · E(e₀,w₂)`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem act_zup_ev (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0)
    (i : Fin (m + 1)) :
    act (zup b c w hw) (Pi.single (.inl i) 1) =
      Pi.single (.inl i) 1 - Bf b c (Pi.single (.inl i) 1) w • E0 m := by
  unfold zup
  rw [act_eichGL]
  unfold eichFun
  have : Bf b c (Pi.single (.inl i) (1 : K) : Idx (m + 1) → K) (E0 m) = 0 := by
    rw [Bf_E0_right]; simp
  rw [this]; simp

theorem act_zlow_inv_fv (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0)
    (j : Fin (m + 1)) :
    act (zlow b c w hw)⁻¹ (Pi.single (.inr (.inl j)) 1) =
      Pi.single (.inr (.inl j)) 1 + Bf b c (Pi.single (.inr (.inl j)) 1) w • F0 m := by
  rw [zlow_inv b c w hw ⟨by simp [hw.1], by simp [hw.2]⟩]
  unfold zlow
  rw [act_eichGL]
  unfold eichFun
  have : Bf b c (Pi.single (.inr (.inl j)) (1 : K) : Idx (m + 1) → K) (F0 m) = 0 := by
    rw [Bf_F0_right]; simp
  rw [this, Bf_neg_right]; simp

theorem Bf_act_swap (b c : K) {z : GL (Idx m) K} (hz : z ∈ IsoG (Q m K b c)) (x y : Idx m → K) :
    Bf b c (act z x) y = Bf b c x (act z⁻¹ y) := by
  have := Bf_act_of_mem (b := b) (c := c) hz x (act z⁻¹ y)
  rwa [act_act_inv] at this

theorem gram_entry (b c : K) {G : GL (Idx m) K} (w₁ w₂ : Idx (m + 1) → K)
    (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0) (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0)
    (i j : Fin (m + 1)) :
    Bf b c (act (zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂) (Pi.single (.inl i) 1))
        (Pi.single (.inr (.inl j)) 1) =
      Bf b c (act (embGL0 m K G) (Pi.single (.inl i) 1)) (Pi.single (.inr (.inl j)) 1) +
        Bf b c (Pi.single (.inr (.inl j)) 1) w₁ * (if i = 0 then 1 else 0) -
        Bf b c (Pi.single (.inl i) 1) w₂ * (if j = 0 then 1 else 0) -
        Bf b c (Pi.single (.inl i) 1) w₂ * Bf b c (Pi.single (.inr (.inl j)) 1) w₁ := by
  have hz : zlow b c w₁ h₁ ∈ IsoG (Q (m + 1) K b c) := eichGL_mem_iso b c _ _ _ _
  rw [act_mul, act_mul, Bf_act_swap b c hz, act_zup_ev, act_zlow_inv_fv, act_sub, act_smul,
    emb0_fix_E0]
  simp only [Bf_sub_left, Bf_smul_left, Bf_add_right, Bf_smul_right]
  have h1 : Bf b c (act (embGL0 m K G) (Pi.single (.inl i) 1)) (F0 m) = if i = 0 then 1 else 0 := by
    rw [Bf_F0_right, act_emb0_e0]; simp [Pi.single_apply, eq_comm]
  have h2 : Bf b c (E0 m) (Pi.single (.inr (.inl j)) 1) = if j = 0 then 1 else 0 := by
    rw [Bf_comm, Bf_E0_right]; simp [Pi.single_apply, eq_comm]
  rw [h1, h2, Bf_E0_F0]
  ring

theorem restr_ev_succ (i : Fin m) :
    restr (Pi.single (.inl i.succ) (1 : K) : Idx (m + 1) → K) = Pi.single (.inl i) 1 := by
  funext p
  rcases p with (a | a | a) <;>
    simp [restr, ι0, splitFun0, Pi.single_apply, Fin.succ_inj]

theorem restr_fv_succ (j : Fin m) :
    restr (Pi.single (.inr (.inl j.succ)) (1 : K) : Idx (m + 1) → K) = Pi.single (.inr (.inl j)) 1 := by
  funext p
  rcases p with (a | a | a) <;>
    simp [restr, ι0, splitFun0, Pi.single_apply, Fin.succ_inj]

theorem N_succ_succ (b c : K) (G : GL (Idx m) K) (i j : Fin m) :
    Bf b c (act (embGL0 m K G) (Pi.single (.inl i.succ) 1)) (Pi.single (.inr (.inl j.succ)) 1) =
      Bf b c (act G (Pi.single (.inl i) 1)) (Pi.single (.inr (.inl j)) 1) := by
  rw [Bf_split, act_emb0_e0, restr_act_emb0, restr_fv_succ, restr_ev_succ]
  simp [Pi.single_apply, act]

theorem N_succ_zero (b c : K) (G : GL (Idx m) K) (i : Fin m) :
    Bf b c (act (embGL0 m K G) (Pi.single (.inl i.succ) 1)) (Pi.single (.inr (.inl 0)) 1) = 0 := by
  have : (Pi.single (.inr (.inl 0)) 1 : Idx (m + 1) → K) = F0 m := rfl
  rw [this, Bf_F0_right, act_emb0_e0]; simp [Pi.single_apply]

theorem N_zero_succ (b c : K) (G : GL (Idx m) K) (j : Fin m) :
    Bf b c (act (embGL0 m K G) (Pi.single (.inl 0) 1)) (Pi.single (.inr (.inl j.succ)) 1) = 0 := by
  have : (Pi.single (.inl 0) 1 : Idx (m + 1) → K) = E0 m := rfl
  rw [this, emb0_fix_E0, Bf_comm, Bf_E0_right]; simp [Pi.single_apply]

theorem N_zero_zero (b c : K) (G : GL (Idx m) K) :
    Bf b c (act (embGL0 m K G) (Pi.single (.inl 0) 1)) (Pi.single (.inr (.inl 0)) 1) = 1 := by
  have : (Pi.single (.inl 0) 1 : Idx (m + 1) → K) = E0 m := rfl
  have h2 : (Pi.single (.inr (.inl 0)) 1 : Idx (m + 1) → K) = F0 m := rfl
  rw [this, h2, emb0_fix_E0, Bf_E0_F0]

theorem gram_det (b c : K) (G : GL (Idx m) K) (w₁ w₂ : Idx (m + 1) → K)
    (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0) (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0) :
    (Matrix.of fun i j : Fin (m + 1) => Bf b c
      (act (zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂) (Pi.single (.inl i) 1))
      (Pi.single (.inr (.inl j)) 1)).det =
    (Matrix.of fun i j : Fin m => Bf b c (act G (Pi.single (.inl i) 1))
      (Pi.single (.inr (.inl j)) 1)).det := by
  have hd0 : Bf b c (Pi.single (.inr (.inl 0)) (1 : K) : Idx (m + 1) → K) w₁ = 0 := by
    have : (Pi.single (.inr (.inl 0)) 1 : Idx (m + 1) → K) = F0 m := rfl
    rw [this, Bf_comm, Bf_F0_right]; exact h₁.1
  have hc0 : Bf b c (Pi.single (.inl 0) (1 : K) : Idx (m + 1) → K) w₂ = 0 := by
    have : (Pi.single (.inl 0) 1 : Idx (m + 1) → K) = E0 m := rfl
    rw [this, Bf_comm, Bf_E0_right]; exact h₂.2
  rw [det_schur_fin m _ (by simp only [Matrix.of_apply, gram_entry, N_zero_zero, hd0, hc0]; simp)]
  congr 1
  ext i j
  simp only [Matrix.of_apply, gram_entry, N_zero_zero, N_succ_succ, N_succ_zero, N_zero_succ, hd0,
    hc0, Fin.succ_ne_zero, if_false, if_true]
  ring

end CFSG.LeanEval.Ore.OmegaMinus
