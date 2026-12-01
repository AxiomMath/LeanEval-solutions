module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.NotNegA

/-!
# A decomposition with `G = −1` forces type S
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem coe_neg_one_gl : (((-1 : GL (Idx m) K)) : Matrix (Idx m) (Idx m) K) = -1 := by
  simp

theorem neg_one_mem_isoG (b c : K) : (-1 : GL (Idx m) K) ∈ IsoG (Q m K b c) := by
  rw [mem_isoG]
  intro v
  rw [coe_neg_one_gl, Matrix.neg_mulVec, Matrix.one_mulVec]
  have := Q_smul (b := b) (c := c) (-1 : K) v
  simpa using this

theorem act_emb_neg (b c : K) {u : Idx (m + 1) → K} (hu : IsW u) :
    act (embGL0 m K (-1)) u = -u := by
  have hL := Lev_emb0 b c (neg_one_mem_isoG (m := m) b c)
  have hW : IsW (act (embGL0 m K (-1)) u + u) := (hL.W hu).add hu
  apply eq_neg_of_add_eq_zero_left
  apply eq_zero_of_restr _ hW
  have h1 := restr_act_emb0 (m := m) (K := K) (-1) u
  funext j
  have := congrFun h1 j
  simp only [restr, Pi.add_apply] at this ⊢
  rw [this, coe_neg_one_gl, Matrix.neg_mulVec, Matrix.one_mulVec]
  simp [restr]


theorem eichF_e (b c : K) {w : Idx (m + 1) → K} (hw : IsW w) (x : Idx (m + 1) → K) :
    eichFun b c (F0 m) w x (.inl 0) = x (.inl 0) := by
  rw [eichFun_F0_apply]
  simp [hw.1, F0_e]

theorem eichF_strip (b c : K) {w : Idx (m + 1) → K} (hw : IsW w) (x : Idx (m + 1) → K) :
    strip (eichFun b c (F0 m) w x) = strip x + x (.inl 0) • w := by
  rw [eichFun_F0_apply, strip_sub, strip_sub, strip_add, strip_smul, strip_smul, strip_smul,
    strip_of_isW hw, strip_F0]
  simp

theorem typeS_of_decomp (b c : K) {g' : GL (Idx (m + 1)) K} {w1 w2 : Idx (m + 1) → K}
    (h1 : w1 (.inl 0) = 0 ∧ w1 (.inr (.inl 0)) = 0) (h2 : w2 (.inl 0) = 0 ∧ w2 (.inr (.inl 0)) = 0)
    (hdec : g' = zlow b c w1 h1 * embGL0 m K (-1) * zup b c w2 h2) : TypeS b c g' := by
  have h1' : IsW w1 := h1
  have hup : ∀ x, act (zup b c w2 h2) x = eichFun b c (E0 m) w2 x := fun x => by
    unfold zup; rw [act_eichGL]
  have hlow : ∀ x, act (zlow b c w1 h1) x = eichFun b c (F0 m) w1 x := fun x => by
    unfold zlow; rw [act_eichGL]
  have hE0 : strip (act g' (E0 m)) = w1 := by
    rw [hdec, act_mul, act_mul, act_zup_E0 b c w2 h2, emb0_fix_E0, hlow, eichF_strip b c h1', strip_E0]
    simp [E0_e, strip_of_isW h1']
  intro v hv
  have hs1 : act (zup b c w2 h2) v = v - Bf b c v w2 • E0 m := by
    rw [hup, eichFun_E0_apply, hv.2]
    simp
  have hs2 : act (embGL0 m K (-1)) (act (zup b c w2 h2) v) = -v - Bf b c v w2 • E0 m := by
    rw [hs1, act_sub, act_smul, act_emb_neg b c hv, emb0_fix_E0]
  have hv' : act g' v = eichFun b c (F0 m) w1 (-v - Bf b c v w2 • E0 m) := by
    rw [hdec, act_mul, act_mul, hs2, hlow]
  rw [hv', hE0, eichF_strip b c h1', eichF_e b c h1']
  have e1 : strip (-v - Bf b c v w2 • E0 m) = -v := by
    rw [strip_sub, strip_neg, strip_smul, strip_E0, strip_of_isW hv]; simp
  have e2 : (-v - Bf b c v w2 • E0 m : Idx (m + 1) → K) (.inl 0) = - Bf b c v w2 := by
    simp [hv.1, E0_e]
  rw [e1, e2]


theorem Q_zero' (b c : K) : Q (m + 1) K b c (0 : Idx (m + 1) → K) = 0 := by
  have := Q_smul (b := b) (c := c) (0 : K) (0 : Idx (m + 1) → K)
  simpa using this

theorem Q_neg' (b c : K) (w : Idx (m + 1) → K) : Q (m + 1) K b c (-w) = Q (m + 1) K b c w := by
  have := Q_smul (b := b) (c := c) (-1 : K) w
  simpa using this

theorem stepB (b c : K) {g r : GL (Idx (m + 1)) K} (hI : g ∈ IsoG (Q (m + 1) K b c))
    (hp : act g (E0 m) (.inl 0) = 1) (hS : TypeS b c g) (ha0 : strip (act g (E0 m)) = 0)
    {w : Idx (m + 1) → K} (hw : IsW w) (hQw : Q (m + 1) K b c w = 0)
    (hperp : Bf b c (strip (act g (F0 m))) w = 0)
    (hr : ∀ x, act r x = eichFun b c (F0 m) w x)
    (hri : ∀ x, act r⁻¹ x = eichFun b c (F0 m) (-w) x) :
    act (r * g * r⁻¹) (E0 m) = E0 m + (2 : K) • w := by
  have hXd := typeS_E0 b c hI hp
  rw [ha0, Q_zero'] at hXd
  have hX : act g (E0 m) = E0 m := by rw [hXd]; simp
  have hrE : act r⁻¹ (E0 m) = E0 m - w := by
    rw [hri, eichFun_F0_apply]
    have h1 : Bf b c (E0 m) (-w) = 0 := by rw [Bf_neg_right, Bf_E0_W b c hw, neg_zero]
    rw [h1, Q_neg', hQw, E0_e]
    simp [sub_eq_add_neg]
  have hy : act g w = - w := by
    have hd := typeS_act b c hI hp hS hw
    rw [ha0, Q_zero'] at hd
    have hBz : Bf b c w (0 : Idx (m + 1) → K) = 0 := by rw [Bf_comm]; exact Bf_zero_left b c w
    rw [hBz] at hd
    simp only [mul_zero, sub_zero, zero_smul, add_zero, smul_zero] at hd
    set e := act g w (.inl 0) with he
    have he0 : e = 0 := by
      set y := act g (F0 m) with hyd
      have hyf : y (.inr (.inl 0)) = 1 := by
        have hB := Bf_act_of_mem (b := b) (c := c) hI (F0 m) (E0 m)
        rw [hX, ← hyd, Bf_E0_right, Bf_comm, Bf_E0_F0] at hB
        exact hB
      have hB := Bf_act_of_mem (b := b) (c := c) hI (F0 m) w
      rw [Bf_F0_W b c hw, ← hyd, hd, Bf_add_right, Bf_smul_right, Bf_E0_right, hyf,
        Bf_neg_right] at hB
      have hyw : Bf b c y w = 0 := by
        rw [Bf_decomp, hw.1, hw.2, strip_of_isW hw]
        simpa using hperp
      rw [hyw] at hB
      linear_combination hB
    rw [hd, he0]; simp
  have hg : act g (E0 m - w) = E0 m + w := by
    rw [act_sub, hX, hy]; abel
  rw [act_mul, act_mul, hrE, hg, hr, eichFun_F0_apply, Bf_add_left, Bf_E0_W b c hw, Bf_self, hQw]
  simp only [Pi.add_apply, hw.1, E0_e, mul_zero, zero_add, add_zero, one_smul, zero_smul, sub_zero]
  module

end CFSG.LeanEval.Ore.OmegaMinus
