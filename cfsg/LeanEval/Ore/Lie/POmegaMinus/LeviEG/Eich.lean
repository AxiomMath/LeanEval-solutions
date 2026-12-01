module

public import LeanEval.Ore.Lie.POmegaMinus.Levi

/-!
# Algebra of Eichler transformations (Ω⁻ Levi–EG)

Conjugation, rescaling and addition formulas for `eichGL`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem act_ext' {A B : GL (Idx m) K} (h : ∀ x, act A x = act B x) : A = B := by
  refine Units.ext (Matrix.ext_of_mulVec_single fun i => ?_)
  exact h (Pi.single i 1)

/-- Conjugating an Eichler transformation by an isometry. -/
theorem conj_eichGL' (b c : K) {k : GL (Idx m) K} (hk : k ∈ IsoG (Q m K b c))
    (e w : Idx m → K) (he : Q m K b c e = 0) (hew : Bf b c e w = 0)
    (he' : Q m K b c (act k e) = 0) (hew' : Bf b c (act k e) (act k w) = 0) :
    k * eichGL b c e w he hew * k⁻¹ = eichGL b c (act k e) (act k w) he' hew' := by
  apply act_ext'
  intro x
  rw [act_mul, act_mul, act_eichGL, act_eichGL]
  unfold eichFun
  have hy : act k (act k⁻¹ x) = x := act_act_inv k x
  have h1 : Bf b c (act k⁻¹ x) e = Bf b c x (act k e) := by
    have := Bf_act_of_mem (b := b) (c := c) hk (act k⁻¹ x) e
    rw [hy] at this; exact this.symm
  have h2 : Bf b c (act k⁻¹ x) w = Bf b c x (act k w) := by
    have := Bf_act_of_mem (b := b) (c := c) hk (act k⁻¹ x) w
    rw [hy] at this; exact this.symm
  have h3 : Q m K b c (act k w) = Q m K b c w := Q_act_of_mem b c hk w
  rw [act_sub, act_sub, act_add, act_smul, act_smul, act_smul, hy, h1, h2, h3]

/-- Rescaling the singular vector. -/
theorem eichGL_smul_left (b c : K) (s : K) (e w : Idx m → K) (he : Q m K b c e = 0)
    (hew : Bf b c e w = 0) (he' : Q m K b c (s • e) = 0) (hsw : Bf b c (s • e) w = 0)
    (hew' : Bf b c e (s • w) = 0) :
    eichGL b c (s • e) w he' hsw = eichGL b c e (s • w) he hew' := by
  apply act_ext'
  intro x
  rw [act_eichGL, act_eichGL]
  unfold eichFun
  have hQ : Q m K b c (s • w) = s ^ 2 * Q m K b c w := Q_smul s w
  simp only [Bf_smul_right, Bf_smul_left, hQ]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Eichler transformations with a common singular vector add. -/
theorem eichGL_mul (b c : K) (e w w' : Idx m → K) (he : Q m K b c e = 0)
    (hew : Bf b c e w = 0) (hew' : Bf b c e w' = 0) (hs : Bf b c e (w + w') = 0) :
    eichGL b c e w he hew * eichGL b c e w' he hew' = eichGL b c e (w + w') he hs := by
  apply act_ext'
  intro x
  rw [act_mul, act_eichGL, act_eichGL, act_eichGL]
  have hee : Bf b c e e = 0 := by rw [Bf_self, he]; ring
  have hwe : Bf b c w e = 0 := by rw [Bf_comm]; exact hew
  have hwe' : Bf b c w' e = 0 := by rw [Bf_comm]; exact hew'
  have hQ : Q m K b c (w + w') = Q m K b c w + Q m K b c w' + Bf b c w w' := Q_add w w'
  unfold eichFun
  have a1 : Bf b c (x + Bf b c x e • w' - Bf b c x w' • e - (Q m K b c w' * Bf b c x e) • e) e
      = Bf b c x e := by
    simp only [Bf_sub_left, Bf_add_left, Bf_smul_left, hwe', hee]; ring
  have a2 : Bf b c (x + Bf b c x e • w' - Bf b c x w' • e - (Q m K b c w' * Bf b c x e) • e) w
      = Bf b c x w + Bf b c x e * Bf b c w' w := by
    simp only [Bf_sub_left, Bf_add_left, Bf_smul_left, hew]; ring
  rw [a1, a2, hQ, Bf_add_right, Bf_comm (v := w') (w := w)]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem eichGL_zero (b c : K) (e : Idx m → K) (he : Q m K b c e = 0) (h0 : Bf b c e 0 = 0) :
    eichGL b c e 0 he h0 = 1 := by
  apply act_ext'
  intro x
  rw [act_eichGL, act_one]
  unfold eichFun
  have hQ : Q m K b c (0 : Idx m → K) = 0 := by
    have := Q_smul (b := b) (c := c) (0 : K) (0 : Idx m → K); simpa using this
  have hB : Bf b c x 0 = 0 := by
    have := Bf_smul_right (b := b) (c := c) (0 : K) x x; simpa using this
  rw [hB, hQ]; simp

end CFSG.LeanEval.Ore.OmegaMinus
