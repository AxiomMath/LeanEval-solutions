module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Step
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Helper lemmas for the Ω⁻ pivot inputs: transitivity on singular vectors
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- `4c - b² ≠ 0` for an anisotropic plane over a finite field. -/
theorem disc_ne [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) : 4 * c - b ^ 2 ≠ 0 := by
  intro h
  by_cases h2 : (2 : K) = 0
  · have h4 : (4 : K) = 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this, h2, zero_mul]
    rw [h4, zero_mul, zero_sub, neg_eq_zero] at h
    have hb : b = 0 := pow_eq_zero_iff (two_ne_zero' ℕ) |>.1 h
    haveI : Fintype K := Fintype.ofFinite K
    have hchar : ringChar K = 2 := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h2)
      exact ringChar.eq K 2
    obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two hchar c
    apply hbc s
    rw [hb, zero_mul, add_zero, hs, pow_two, ← two_mul, h2, zero_mul]
  · apply hbc (-b / 2)
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have : (-b / 2) ^ 2 + b * (-b / 2) + c = (4 * c - b ^ 2) / 4 := by
      field_simp
      ring
    rw [this, h, zero_div]


theorem Bf_single_inr_inl (b c : K) (v : Idx (m + 1) → K) (i : Fin (m + 1)) :
    Bf b c v (Pi.single (.inr (.inl i)) 1) = v (.inl i) := by
  unfold Bf
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

theorem Bf_single_inl (b c : K) (v : Idx (m + 1) → K) (i : Fin (m + 1)) :
    Bf b c v (Pi.single (.inl i) 1) = v (.inr (.inl i)) := by
  unfold Bf
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

theorem Bf_single_p0 (b c : K) (v : Idx (m + 1) → K) :
    Bf b c v (Pi.single (.inr (.inr 0)) 1) = 2 * v (.inr (.inr 0)) + b * v (.inr (.inr 1)) := by
  unfold Bf
  simp [Pi.single_apply]

theorem Bf_single_p1 (b c : K) (v : Idx (m + 1) → K) :
    Bf b c v (Pi.single (.inr (.inr 1)) 1) = b * v (.inr (.inr 0)) + 2 * c * v (.inr (.inr 1)) := by
  unfold Bf
  simp [Pi.single_apply]


theorem exists_W_dual [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (v : Idx (m + 1) → K) (hv : IsW v) (hv0 : v ≠ 0) :
    ∃ w : Idx (m + 1) → K, IsW w ∧ Bf b c v w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hv0
  have hd := disc_ne b c hbc
  have hW : ∀ k : Idx (m + 1), k ≠ .inl 0 → k ≠ .inr (.inl 0) →
      IsW (Pi.single k 1 : Idx (m + 1) → K) := fun k h1 h2 => by
    refine ⟨?_, ?_⟩
    · simp [Pi.single_apply, Ne.symm h1]
    · simp [Pi.single_apply, Ne.symm h2]
  have p0 := hcon _ (hW (.inr (.inr 0)) (by simp) (by simp))
  have p1 := hcon _ (hW (.inr (.inr 1)) (by simp) (by simp))
  rw [Bf_single_p0] at p0
  rw [Bf_single_p1] at p1
  funext k
  rcases k with i | i | j
  · by_cases hi : i = 0
    · subst hi; exact hv.1
    · have := hcon _ (hW (.inr (.inl i)) (by simp) (by simp [hi]))
      rwa [Bf_single_inr_inl] at this
  · by_cases hi : i = 0
    · subst hi; exact hv.2
    · have := hcon _ (hW (.inl i) (by simp [hi]) (by simp))
      rwa [Bf_single_inl] at this
  · fin_cases j
    · have : (4 * c - b ^ 2) * v (.inr (.inr 0)) = 0 := by linear_combination (2 * c) * p0 - b * p1
      exact (mul_eq_zero.1 this).resolve_left hd
    · have : (4 * c - b ^ 2) * v (.inr (.inr 1)) = 0 := by linear_combination (2) * p1 - b * p0
      exact (mul_eq_zero.1 this).resolve_left hd


/-- the swap `E₀ ↔ F₀` (all `eᵢ ↔ fᵢ`) -/
@[expose] noncomputable def swE (m : ℕ) (K : Type) [Field K] : GL (Idx (m + 1)) K :=
  permGL (sw_sw (m := m + 1))

theorem swE_mem (b c : K) : swE m K ∈ IsoG (Q (m + 1) K b c) :=
  isoG_of_iso' b c (perm_mem_iso b c)

theorem act_swE (v : Idx (m + 1) → K) (k : Idx (m + 1)) : act (swE m K) v k = v (sw (m + 1) k) := by
  unfold act swE
  rw [coe_permGL, permMat_mulVec]

theorem swE_E0 : act (swE m K) (E0 m) = F0 m := by
  funext k
  rw [act_swE]
  simp only [E0, F0, sw, Pi.single_apply]
  rcases k with i | i | j <;> simp

theorem swE_F0 : act (swE m K) (F0 m) = E0 m := by
  funext k
  rw [act_swE]
  simp only [E0, F0, sw, Pi.single_apply]
  rcases k with i | i | j <;> simp

theorem trans_f_ne (b c : K) (x : Idx (m + 1) → K) (hx : Q (m + 1) K b c x = 0)
    (hf : x (.inr (.inl 0)) ≠ 0) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), act k x = E0 m := by
  set s := x (.inr (.inl 0)) with hs
  set y : Idx (m + 1) → K := s⁻¹ • x with hy
  have hy1 : y (.inr (.inl 0)) = 1 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hf
  have hQy : Q (m + 1) K b c y = 0 := by rw [hy, Q_smul, hx, mul_zero]
  set E := eichGL b c (E0 m) (strip y) (Q_E0 b c) (Bf_E0_strip b c _ (strip_f0 y)) with hE
  have hEF : act E (F0 m) = y := by
    rw [hE, act_eichGL]; exact eichFun_strip_F0 b c y hy1 hQy
  have hEm : E ∈ IsoG (Q (m + 1) K b c) := eichGL_mem_iso b c _ _ _ _
  refine ⟨swE m K * Dt m K (Units.mk0 s hf) * E⁻¹,
    (IsoG _).mul_mem ((IsoG _).mul_mem (swE_mem b c) (isoG_of_iso' b c (Dt_mem_iso b c _)))
      ((IsoG _).inv_mem hEm), ?_⟩
  have hxs : x = s • y := by rw [hy, smul_smul, mul_inv_cancel₀ hf, one_smul]
  have h1 : act E⁻¹ y = F0 m := by rw [← hEF, act_inv_act]
  rw [act_mul, act_mul, hxs, act_smul, h1, act_smul, Dt_F0, smul_smul]
  have : s * ((Units.mk0 s hf)⁻¹ : Kˣ) = 1 := by simp [Units.val_inv_eq_inv_val, mul_inv_cancel₀ hf]
  rw [this, one_smul, swE_F0]


theorem exists_two_ne [Finite K] (hK : 3 ≤ Nat.card K) : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
  classical
  by_contra h
  push Not at h
  haveI : Fintype K := Fintype.ofFinite K
  have : (Finset.univ : Finset K) ⊆ {0, 1} := by
    intro a _
    by_cases h0 : a = 0
    · simp [h0]
    · simp [h a h0]
  have h2 := Finset.card_le_card this
  have h3 : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h2
  omega

theorem trans_e_ne [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hK : 3 ≤ Nat.card K) (x : Idx (m + 1) → K) (hx : Q (m + 1) K b c x = 0)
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
  · obtain ⟨w0, hw0, hB⟩ := exists_W_dual b c hbc (strip x) (IsW.strip x) hs
    have hBx : Bf b c x w0 = Bf b c (strip x) w0 := by
      conv_lhs => rw [decomp x, hf]
      simp [Bf_add_left, Bf_smul_left, Bf_E0_W b c hw0]
    obtain ⟨t, ht0, htB⟩ : ∃ t : K, t ≠ 0 ∧
        Bf b c (strip x) w0 + t * (Q (m + 1) K b c w0 * x (.inl 0)) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a, ha0, ha1⟩ := exists_two_ne hK
      have e1 := hcon 1 one_ne_zero
      have e2 := hcon a ha0
      have hR : Q (m + 1) K b c w0 * x (.inl 0) = 0 := by
        have : (a - 1) * (Q (m + 1) K b c w0 * x (.inl 0)) = 0 := by linear_combination e2 - e1
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ha1)
      apply hB
      rw [hR, mul_zero, add_zero] at e1
      exact e1
    have hwt : (t • w0) (.inl 0) = 0 := by simp [hw0.1]
    set E' := eichGL b c (F0 m) (t • w0) (Q_F0 b c) (Bf_F0_strip b c _ hwt) with hE'
    have hE'm : E' ∈ IsoG (Q (m + 1) K b c) := eichGL_mem_iso b c _ _ _ _
    set y := act E' x with hy
    have hyf : y (.inr (.inl 0)) =
        -(t * (Bf b c (strip x) w0 + t * (Q (m + 1) K b c w0 * x (.inl 0)))) := by
      rw [hy, hE', act_eichGL]
      unfold eichFun
      rw [Bf_F0_right, Bf_smul_right, Q_smul, hBx]
      simp [F0, hf, hw0.2]
      ring
    have hQy : Q (m + 1) K b c y = 0 := by rw [hy, Q_act_of_mem b c hE'm, hx]
    obtain ⟨k', hk', hk'y⟩ := trans_f_ne b c y hQy (by
      rw [hyf]; exact neg_ne_zero.2 (mul_ne_zero ht0 htB))
    exact ⟨k' * E', (IsoG _).mul_mem hk' hE'm, by rw [act_mul]; exact hk'y⟩


theorem trans_W [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hK : 3 ≤ Nat.card K) (x : Idx (m + 1) → K) (hx0 : x ≠ 0)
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
  obtain ⟨k', hk', hk'y⟩ := trans_e_ne b c hbc hK y hQy hyf (by rw [hye]; exact neg_ne_zero.2 hB)
  exact ⟨k' * E, (IsoG _).mul_mem hk' hEm, by rw [act_mul]; exact hk'y⟩

theorem trans_singular_aux [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hK : 3 ≤ Nat.card K) (x : Idx (m + 1) → K) (hx0 : x ≠ 0)
    (hx : Q (m + 1) K b c x = 0) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), act k x = E0 m := by
  by_cases hf : x (.inr (.inl 0)) = 0
  · by_cases he : x (.inl 0) = 0
    · exact trans_W b c hbc hK x hx0 hx hf he
    · exact trans_e_ne b c hbc hK x hx hf he
  · exact trans_f_ne b c x hx hf

end CFSG.LeanEval.Ore.OmegaMinus