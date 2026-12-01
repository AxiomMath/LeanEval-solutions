module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Pivot

/-!
# The pivot lemma for every finite field (including `𝔽₂`)

`trans_e_ne` chose a scalar `t ∉ {0,1}`; with a *singular* dual vector `w₀` (`exists_sing_W`) the
expression `B(strip x, w₀) + t·Q(w₀)·x₀` is `B(strip x, w₀) ≠ 0` for `t = 1`.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem trans_e_ne_any [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hm : 1 ≤ m)
    (x : Idx (m + 1) → K) (hx : Q (m + 1) K b c x = 0)
    (hf : x (.inr (.inl 0)) = 0) (he : x (.inl 0) ≠ 0) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), act k x = E0 m := by
  by_cases hs : strip x = 0
  · obtain ⟨α, hα⟩ : ∃ α : Kˣ, (α : K) = x (.inl 0) := ⟨Units.mk0 _ he, rfl⟩
    have hxe : x = (α : K) • E0 m := by
      rw [hα]
      conv_lhs => rw [decomp x, hf, hs]
      simp
    refine ⟨(Dt m K α)⁻¹, (IsoG _).inv_mem (isoG_of_iso' b c (Dt_mem_iso b c _)), ?_⟩
    rw [hxe, ← Dt_E0, act_inv_act]
  · obtain ⟨w0, hw0, hQ0, hB⟩ := exists_sing_W b c hbc hm (strip x) (IsW.strip x) hs
    have hBx : Bf b c x w0 = Bf b c (strip x) w0 := by
      conv_lhs => rw [decomp x, hf]
      simp [Bf_add_left, Bf_smul_left, Bf_E0_W b c hw0]
    have htB : Bf b c (strip x) w0 + (1 : K) * (Q (m + 1) K b c w0 * x (.inl 0)) ≠ 0 := by
      rw [hQ0]; simpa using hB
    have hwt : ((1 : K) • w0) (.inl 0) = 0 := by simp [hw0.1]
    set E' := eichGL b c (F0 m) ((1 : K) • w0) (Q_F0 b c) (Bf_F0_strip b c _ hwt) with hE'
    have hE'm : E' ∈ IsoG (Q (m + 1) K b c) := eichGL_mem_iso b c _ _ _ _
    set y := act E' x with hy
    have hyf : y (.inr (.inl 0)) =
        -((1 : K) * (Bf b c (strip x) w0 + (1 : K) * (Q (m + 1) K b c w0 * x (.inl 0)))) := by
      rw [hy, hE', act_eichGL]
      unfold eichFun
      rw [Bf_F0_right, Bf_smul_right, Q_smul, hBx]
      simp [F0, hf, hw0.2]
      ring
    have hQy : Q (m + 1) K b c y = 0 := by rw [hy, Q_act_of_mem b c hE'm, hx]
    obtain ⟨k', hk', hk'y⟩ := trans_f_ne b c y hQy (by
      rw [hyf]; exact neg_ne_zero.2 (mul_ne_zero one_ne_zero htB))
    exact ⟨k' * E', (IsoG _).mul_mem hk' hE'm, by rw [act_mul]; exact hk'y⟩

theorem trans_W_any [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hm : 1 ≤ m)
    (x : Idx (m + 1) → K) (hx0 : x ≠ 0)
    (hx : Q (m + 1) K b c x = 0) (hf : x (.inr (.inl 0)) = 0) (he : x (.inl 0) = 0) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), act k x = E0 m := by
  obtain ⟨w, hw, hB⟩ := exists_W_dual b c hbc x ⟨he, hf⟩ hx0
  set E := eichGL b c (E0 m) w (Q_E0 b c) (Bf_E0_strip b c _ hw.2) with hE
  have hEm : E ∈ IsoG (Q (m + 1) K b c) := eichGL_mem_iso b c _ _ _ _
  set y := act E x with hy
  have hye : y (.inl 0) = -Bf b c x w := by
    rw [hy, hE, act_eichGL]
    unfold eichFun
    rw [Bf_E0_right]
    simp [E0, hf, he, hw.1]
  have hyf : y (.inr (.inl 0)) = 0 := by
    rw [hy, hE, act_eichGL]
    unfold eichFun
    rw [Bf_E0_right]
    simp [E0, hf, hw.2]
  have hQy : Q (m + 1) K b c y = 0 := by rw [hy, Q_act_of_mem b c hEm, hx]
  obtain ⟨k', hk', hk'y⟩ := trans_e_ne_any b c hbc hm y hQy hyf (by rw [hye]; exact neg_ne_zero.2 hB)
  exact ⟨k' * E, (IsoG _).mul_mem hk' hEm, by rw [act_mul]; exact hk'y⟩

theorem trans_singular_any [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hm : 1 ≤ m)
    (x : Idx (m + 1) → K) (hx0 : x ≠ 0) (hx : Q (m + 1) K b c x = 0) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), act k x = E0 m := by
  by_cases hf : x (.inr (.inl 0)) = 0
  · by_cases he : x (.inl 0) = 0
    · exact trans_W_any b c hbc hm x hx0 hx hf he
    · exact trans_e_ne_any b c hbc hm x hx hf he
  · exact trans_f_ne b c x hx hf

theorem pivot_exists_any [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hm : 1 ≤ m) (g : GL (Idx (m + 1)) K) (hgI : g ∈ IsoG (Q (m + 1) K b c))
    (hg : g ∉ CFSG.Open.StatedScalars (Idx (m + 1)) K) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), Bf b c (act (k * g * k⁻¹) (E0 m)) (F0 m) = 1 := by
  obtain ⟨e, he0, heq, hne⟩ := exists_noteigen hm b c g hg
  obtain ⟨k₁, hk₁, hk₁e⟩ := trans_singular_any b c hbc hm e he0 heq
  set x : Idx (m + 1) → K := act (k₁ * g * k₁⁻¹) (E0 m) with hx
  have hxe : x = act k₁ (act g e) := by
    rw [hx, act_mul, act_mul, ← hk₁e, act_inv_act]
  have hxq : Q (m + 1) K b c x = 0 := by
    rw [hx, Q_act_of_mem b c ((IsoG _).mul_mem ((IsoG _).mul_mem hk₁ hgI) ((IsoG _).inv_mem hk₁)),
      Q_E0]
  have hxl : ∀ r : K, x ≠ r • E0 m := by
    intro r hr
    apply hne r
    have : act k₁⁻¹ x = act k₁⁻¹ (r • E0 m) := by rw [hr]
    rw [hxe, act_inv_act, act_smul, ← hk₁e, act_inv_act] at this
    exact this
  obtain ⟨w, hw, hwB⟩ := exists_w_pivot b c hbc hm x hxq hxl
  set z := zup b c w hw with hz
  have hzI : z ∈ IsoG (Q (m + 1) K b c) := eichGL_mem_iso b c _ _ _ _
  have hzE : act z (E0 m) = E0 m := act_zup_E0 b c w hw
  have hzF : act z (F0 m) = F0 m + w - Q (m + 1) K b c w • E0 m := by
    rw [hz]; unfold zup; rw [act_eichGL]; exact eichFun_E0_F0 b c w hw.1
  refine ⟨z⁻¹ * k₁, (IsoG _).mul_mem ((IsoG _).inv_mem hzI) hk₁, ?_⟩
  have e1 : (z⁻¹ * k₁) * g * (z⁻¹ * k₁)⁻¹ = z⁻¹ * (k₁ * g * k₁⁻¹) * z := by group
  rw [e1, act_mul, act_mul, hzE, ← hx]
  have h2 := Bf_act_of_mem (b := b) (c := c) hzI (act z⁻¹ x) (F0 m)
  rw [act_act_inv, hzF] at h2
  rw [← h2]
  exact hwB

end CFSG.LeanEval.Ore.OmegaMinus
