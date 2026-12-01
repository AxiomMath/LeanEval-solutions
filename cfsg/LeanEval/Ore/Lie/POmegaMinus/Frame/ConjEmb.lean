module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.Step
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Torus

/-!
# Conjugating `zlow · emb G · zup` by `emb k'`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem GL_ext_act {n : ℕ} {g h : GL (Idx n) K} (e : ∀ v, act g v = act h v) : g = h :=
  Units.ext (Matrix.ext fun i j => by rw [mat_apply_ev, mat_apply_ev, e])

theorem conj_eichGL_frame (b c : K) {n : ℕ} {E : GL (Idx n) K} (hE : E ∈ IsoG (Q n K b c))
    (e w : Idx n → K) (he : Q n K b c e = 0) (hew : Bf b c e w = 0) (hEe : act E e = e)
    (he' : Q n K b c e = 0) (hew' : Bf b c e (act E⁻¹ w) = 0) :
    E⁻¹ * eichGL b c e w he hew * E = eichGL b c e (act E⁻¹ w) he' hew' := by
  apply GL_ext_act
  intro v
  have hEi : E⁻¹ ∈ IsoG (Q n K b c) := (IsoG _).inv_mem hE
  have hEie : act E⁻¹ e = e := by
    have := congrArg (act E⁻¹) hEe
    rw [act_inv_act] at this
    exact this.symm
  rw [act_mul, act_mul, act_eichGL, act_eichGL]
  unfold eichFun
  have hBe : Bf b c (act E v) e = Bf b c v e := by
    have := Bf_act_of_mem (b := b) (c := c) hE v e
    rwa [hEe] at this
  have hBw : Bf b c (act E v) w = Bf b c v (act E⁻¹ w) := by
    have := Bf_act_of_mem (b := b) (c := c) hE v (act E⁻¹ w)
    rwa [act_act_inv] at this
  have hQ : Q n K b c w = Q n K b c (act E⁻¹ w) := by
    rw [Q_act_of_mem b c hEi]
  rw [hBe, hBw, ← hQ, act_sub, act_sub, act_add, act_smul, act_smul, act_smul, act_inv_act, hEie]

theorem conj_emb (b c : K) {k' : GL (Idx m) K} (hk : k' ∈ IsoG (Q m K b c)) (G : GL (Idx m) K)
    (w₁ w₂ : Idx (m + 1) → K)
    (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0) (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0) :
    ∃ (w₁' w₂' : Idx (m + 1) → K) (h₁' : w₁' (.inl 0) = 0 ∧ w₁' (.inr (.inl 0)) = 0)
      (h₂' : w₂' (.inl 0) = 0 ∧ w₂' (.inr (.inl 0)) = 0),
      (embGL0 m K k')⁻¹ * (zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂) * embGL0 m K k' =
        zlow b c w₁' h₁' * embGL0 m K (k'⁻¹ * G * k') * zup b c w₂' h₂' := by
  set E := embGL0 m K k' with hE
  have hEI : E ∈ IsoG (Q (m + 1) K b c) := emb0_mem_isoG b c hk
  have hEi : E⁻¹ = embGL0 m K k'⁻¹ := (map_inv _ _).symm
  have hc0 : ∀ w : Idx (m + 1) → K, w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0 →
      (act E⁻¹ w) (.inl 0) = 0 ∧ (act E⁻¹ w) (.inr (.inl 0)) = 0 := by
    intro w hw
    rw [hEi, act_emb0_e0, act_emb0_f0]; exact hw
  have hF : act E (F0 m) = F0 m := emb0_fix_F0 k'
  have hEe : act E (E0 m) = E0 m := emb0_fix_E0 k'
  have hzl : E⁻¹ * zlow b c w₁ h₁ * E = zlow b c (act E⁻¹ w₁) (hc0 w₁ h₁) :=
    conj_eichGL_frame b c hEI _ _ _ _ hF _ _
  have hzu : E⁻¹ * zup b c w₂ h₂ * E = zup b c (act E⁻¹ w₂) (hc0 w₂ h₂) :=
    conj_eichGL_frame b c hEI _ _ _ _ hEe _ _
  refine ⟨act E⁻¹ w₁, act E⁻¹ w₂, hc0 w₁ h₁, hc0 w₂ h₂, ?_⟩
  have e1 : E⁻¹ * (zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂) * E =
      (E⁻¹ * zlow b c w₁ h₁ * E) * (E⁻¹ * embGL0 m K G * E) * (E⁻¹ * zup b c w₂ h₂ * E) := by group
  have e2 : E⁻¹ * embGL0 m K G * E = embGL0 m K (k'⁻¹ * G * k') := by
    rw [hEi, hE]; simp [map_mul]
  rw [e1, hzl, hzu, e2]

end CFSG.LeanEval.Ore.OmegaMinus
