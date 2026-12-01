module

public import LeanEval.Ore.Lie.POmegaMinus.Embed0
public import LeanEval.Ore.Lie.POmegaMinus.Act

/-!
# Levi step for Ω⁻: splitting off the extreme hyperbolic pair `(e₀, f₀)`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- First hyperbolic basis vectors. -/
@[expose] def E0 (m : ℕ) : Idx (m + 1) → K := Pi.single (.inl 0) 1
@[expose] def F0 (m : ℕ) : Idx (m + 1) → K := Pi.single (.inr (.inl 0)) 1

theorem Bf_E0_right (b c : K) (x : Idx (m + 1) → K) : Bf b c x (E0 m) = x (.inr (.inl 0)) := by
  unfold Bf E0
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp
  · intro i _ hi
    simp [Pi.single_apply, hi]
  · simp

theorem Bf_F0_right (b c : K) (x : Idx (m + 1) → K) : Bf b c x (F0 m) = x (.inl 0) := by
  unfold Bf F0
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp
  · intro i _ hi
    simp [Pi.single_apply, hi]
  · simp

theorem Q_E0 (b c : K) : Q (m + 1) K b c (E0 m) = 0 := by
  unfold Q CFSG.MatrixModel.minusQuadCore E0
  simp [Pi.single_apply]

theorem Q_F0 (b c : K) : Q (m + 1) K b c (F0 m) = 0 := by
  unfold Q CFSG.MatrixModel.minusQuadCore F0
  simp [Pi.single_apply]

theorem Bf_E0_F0 (b c : K) : Bf b c (E0 m) (F0 m) = 1 := by
  rw [Bf_comm, Bf_E0_right]; simp [F0]

/-- Remove the `e₀, f₀` coordinates. -/
@[expose] def strip (x : Idx (m + 1) → K) : Idx (m + 1) → K :=
  Function.update (Function.update x (.inl 0) 0) (.inr (.inl 0)) 0

theorem strip_e0 (x : Idx (m + 1) → K) : strip x (.inl 0) = 0 := by
  simp [strip, Function.update_apply]

theorem strip_f0 (x : Idx (m + 1) → K) : strip x (.inr (.inl 0)) = 0 := by
  simp [strip]

theorem decomp (x : Idx (m + 1) → K) :
    x = x (.inl 0) • E0 m + x (.inr (.inl 0)) • F0 m + strip x := by
  funext i
  by_cases h1 : i = .inl 0
  · subst h1; simp [E0, F0, strip, Function.update_apply]
  by_cases h2 : i = .inr (.inl 0)
  · subst h2; simp [E0, F0, strip, Function.update_apply]
  · simp [E0, F0, strip, Function.update_apply, h1, h2, Pi.single_apply]

theorem Q_strip (b c : K) (x : Idx (m + 1) → K) :
    Q (m + 1) K b c x = x (.inl 0) * x (.inr (.inl 0)) + Q (m + 1) K b c (strip x) := by
  unfold Q CFSG.MatrixModel.minusQuadCore
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [strip, Function.update_apply]
  ring

theorem Bf_E0_strip (b c : K) (w : Idx (m + 1) → K) (hf : w (.inr (.inl 0)) = 0) :
    Bf b c (E0 m) w = 0 := by
  rw [Bf_comm, Bf_E0_right, hf]

theorem Bf_F0_strip (b c : K) (w : Idx (m + 1) → K) (he : w (.inl 0) = 0) :
    Bf b c (F0 m) w = 0 := by
  rw [Bf_comm, Bf_F0_right, he]

theorem Bf_E0_E0 (b c : K) : Bf b c (E0 m) (E0 m) = 0 := by
  rw [Bf_E0_right]; simp [E0]

theorem Bf_F0_F0 (b c : K) : Bf b c (F0 m) (F0 m) = 0 := by
  rw [Bf_F0_right]; simp [F0]

theorem eichFun_F0_E0 (b c : K) (w : Idx (m + 1) → K) (hf : w (.inr (.inl 0)) = 0) :
    eichFun b c (F0 m) w (E0 m) = E0 m + w - Q (m + 1) K b c w • F0 m := by
  unfold eichFun
  rw [Bf_E0_F0, Bf_E0_strip b c w hf]
  simp

theorem eichFun_E0_F0 (b c : K) (w : Idx (m + 1) → K) (he : w (.inl 0) = 0) :
    eichFun b c (E0 m) w (F0 m) = F0 m + w - Q (m + 1) K b c w • E0 m := by
  unfold eichFun
  rw [Bf_comm (v := F0 m) (w := E0 m), Bf_E0_F0, Bf_F0_strip b c w he]
  simp

theorem eichFun_F0_F0 (b c : K) (w : Idx (m + 1) → K) (he : w (.inl 0) = 0) :
    eichFun b c (F0 m) w (F0 m) = F0 m := by
  unfold eichFun
  rw [Bf_F0_F0, Bf_F0_strip b c w he]
  simp

theorem eichFun_E0_E0 (b c : K) (w : Idx (m + 1) → K) (hf : w (.inr (.inl 0)) = 0) :
    eichFun b c (E0 m) w (E0 m) = E0 m := by
  unfold eichFun
  rw [Bf_E0_E0, Bf_E0_strip b c w hf]
  simp

theorem eichFun_strip_E0 (b c : K) (x : Idx (m + 1) → K) (hx : x (.inl 0) = 1)
    (hq : Q (m + 1) K b c x = 0) : eichFun b c (F0 m) (strip x) (E0 m) = x := by
  rw [eichFun_F0_E0 b c _ (strip_f0 x)]
  have h := Q_strip b c x
  rw [hq, hx, one_mul] at h
  have hf : x (.inr (.inl 0)) = - Q (m + 1) K b c (strip x) := by linear_combination -h
  conv_rhs => rw [decomp x, hx, hf]
  module

theorem eichFun_strip_F0 (b c : K) (y : Idx (m + 1) → K) (hy : y (.inr (.inl 0)) = 1)
    (hq : Q (m + 1) K b c y = 0) : eichFun b c (E0 m) (strip y) (F0 m) = y := by
  rw [eichFun_E0_F0 b c _ (strip_e0 y)]
  have h := Q_strip b c y
  rw [hq, hy, mul_one] at h
  have he : y (.inl 0) = - Q (m + 1) K b c (strip y) := by linear_combination -h
  conv_rhs => rw [decomp y, hy, he]
  module

/-- `E(e₀, w)` for `w ⊥ ⟨e₀,f₀⟩`: upper unitriangular. -/
@[expose] noncomputable def zup (b c : K) (w : Idx (m + 1) → K)
    (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0) : GL (Idx (m + 1)) K :=
  eichGL b c (E0 m) w (Q_E0 b c) (Bf_E0_strip b c w hw.2)

/-- `E(f₀, w)` for `w ⊥ ⟨e₀,f₀⟩`: lower unitriangular. -/
@[expose] noncomputable def zlow (b c : K) (w : Idx (m + 1) → K)
    (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0) : GL (Idx (m + 1)) K :=
  eichGL b c (F0 m) w (Q_F0 b c) (Bf_F0_strip b c w hw.1)

theorem zup_inv (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0)
    (hw' : (-w) (.inl 0) = 0 ∧ (-w) (.inr (.inl 0)) = 0) :
    (zup b c w hw)⁻¹ = zup b c (-w) hw' := Units.ext rfl

theorem zlow_inv (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0)
    (hw' : (-w) (.inl 0) = 0 ∧ (-w) (.inr (.inl 0)) = 0) :
    (zlow b c w hw)⁻¹ = zlow b c (-w) hw' := Units.ext rfl

theorem act_zlow_E0 (b c : K) (x : Idx (m + 1) → K) (hx : x (.inl 0) = 1)
    (hq : Q (m + 1) K b c x = 0) :
    act (zlow b c (strip x) ⟨strip_e0 x, strip_f0 x⟩) (E0 m) = x := by
  unfold zlow
  rw [act_eichGL]
  exact eichFun_strip_E0 b c x hx hq

theorem act_zup_F0 (b c : K) (y : Idx (m + 1) → K) (hy : y (.inr (.inl 0)) = 1)
    (hq : Q (m + 1 ) K b c y = 0) :
    act (zup b c (strip y) ⟨strip_e0 y, strip_f0 y⟩) (F0 m) = y := by
  unfold zup
  rw [act_eichGL]
  exact eichFun_strip_F0 b c y hy hq

theorem act_zlow_F0 (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0) :
    act (zlow b c w hw) (F0 m) = F0 m := by
  unfold zlow
  rw [act_eichGL]
  exact eichFun_F0_F0 b c w hw.1

theorem act_zup_E0 (b c : K) (w : Idx (m + 1) → K) (hw : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0) :
    act (zup b c w hw) (E0 m) = E0 m := by
  unfold zup
  rw [act_eichGL]
  exact eichFun_E0_E0 b c w hw.2

/-- **Levi step (linear algebra), before extracting the block.** A pivot
`B(g e₀, f₀) = 1` gives `g = E(f₀,w₁) · h · E(e₀,w₂)` with `h ∈ O` fixing `e₀` and `f₀`. -/
theorem levi_aux (b c : K) {g : GL (Idx (m + 1)) K} (hg : g ∈ IsoG (Q (m + 1) K b c))
    (hp : Bf b c (act g (E0 m)) (F0 m) = 1) :
    ∃ (w₁ w₂ : Idx (m + 1) → K) (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0)
      (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0) (h : GL (Idx (m + 1)) K),
      h ∈ IsoG (Q (m + 1) K b c) ∧ act h (E0 m) = E0 m ∧ act h (F0 m) = F0 m ∧
        g = zlow b c w₁ h₁ * h * zup b c w₂ h₂ := by
  set x := act g (E0 m) with hx
  set y := act g⁻¹ (F0 m) with hy
  have hxe : x (.inl 0) = 1 := by rw [← Bf_F0_right b c x, hp]
  have hxq : Q (m + 1) K b c x = 0 := by rw [hx, Q_act_of_mem b c hg, Q_E0]
  have hg' : g⁻¹ ∈ IsoG (Q (m + 1) K b c) := (IsoG _).inv_mem hg
  have hyq : Q (m + 1) K b c y = 0 := by rw [hy, Q_act_of_mem b c hg', Q_F0]
  have hyf : y (.inr (.inl 0)) = 1 := by
    rw [← Bf_E0_right b c y]
    have h1 := Bf_act_of_mem (b := b) (c := c) hg y (E0 m)
    rw [hy, act_act_inv] at h1
    rw [← h1, ← hx, Bf_comm, hp]
  set a := zlow b c (strip x) ⟨strip_e0 x, strip_f0 x⟩ with ha
  set z := zup b c (strip y) ⟨strip_e0 y, strip_f0 y⟩ with hz
  have haE : act a (E0 m) = x := act_zlow_E0 b c x hxe hxq
  have hzF : act z (F0 m) = y := act_zup_F0 b c y hyf hyq
  have haF : act a (F0 m) = F0 m := act_zlow_F0 b c _ _
  have hzE : act z (E0 m) = E0 m := act_zup_E0 b c _ _
  have haI : a ∈ IsoG (Q (m + 1) K b c) := eichGL_mem_iso b c _ _ _ _
  have hzI : z ∈ IsoG (Q (m + 1) K b c) := eichGL_mem_iso b c _ _ _ _
  refine ⟨strip x, -strip y, ⟨strip_e0 x, strip_f0 x⟩, ⟨by simp [strip_e0], by simp [strip_f0]⟩,
    a⁻¹ * g * z, ?_, ?_, ?_, ?_⟩
  · exact (IsoG _).mul_mem ((IsoG _).mul_mem ((IsoG _).inv_mem haI) hg) hzI
  · rw [act_mul, act_mul, hzE, ← hx, ← haE, act_inv_act]
  · rw [act_mul, act_mul, hzF, hy, act_act_inv]
    have := act_inv_act a (F0 m)
    rw [haF] at this
    exact this
  · have : zup b c (-strip y) ⟨by simp [strip_e0], by simp [strip_f0]⟩ = z⁻¹ := (zup_inv ..).symm
    rw [this, ← ha]; group

end CFSG.LeanEval.Ore.OmegaMinus
