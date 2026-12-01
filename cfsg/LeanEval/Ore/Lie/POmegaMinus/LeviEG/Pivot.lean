module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.PivotInputs

/-!
# Pivot existence for Ω⁻
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem Bf_W (b c : K) (x : Idx (m + 1) → K) {w : Idx (m + 1) → K} (hw : IsW w) :
    Bf b c x w = Bf b c (strip x) w := by
  conv_lhs => rw [decomp x]
  rw [Bf_add_left, Bf_add_left, Bf_smul_left, Bf_smul_left, Bf_E0_W b c hw, Bf_F0_W b c hw]
  simp

/-- A second index in the hyperbolic part. -/
@[expose] def i1 (hm : 1 ≤ m) : Fin (m + 1) := ⟨1, by omega⟩

theorem i1_ne (hm : 1 ≤ m) : i1 hm ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [i1] at this

theorem exists_W_Q (b c : K) (hm : 1 ≤ m) (t : K) : ∃ w : Idx (m + 1) → K, IsW w ∧ Q (m + 1) K b c w = t := by
  refine ⟨Pi.single (.inl (i1 hm)) 1 + Pi.single (.inr (.inl (i1 hm))) t, ⟨?_, ?_⟩, ?_⟩
  · simp [Pi.single_apply, i1_ne hm |>.symm]
  · simp [Pi.single_apply, i1_ne hm |>.symm]
  · unfold Q CFSG.MatrixModel.minusQuadCore
    rw [Finset.sum_eq_single (i1 hm)]
    · simp [Pi.single_apply]
    · intro j _ hj
      simp [Pi.single_apply, hj]
    · simp
    
/-- Vector with `e_i`-coordinate `p`, `f_i`-coordinate `q` and anisotropic part `(u,v)`. -/
@[expose] def shp (i : Fin (m + 1)) (p q u v : K) : Idx (m + 1) → K :=
  Pi.single (.inl i) p + Pi.single (.inr (.inl i)) q + Pi.single (.inr (.inr 0)) u +
    Pi.single (.inr (.inr 1)) v

theorem shp_apply_e (i j : Fin (m + 1)) (p q u v : K) :
    shp i p q u v (.inl j) = if j = i then p else 0 := by
  simp [shp, Pi.single_apply]

theorem shp_apply_f (i j : Fin (m + 1)) (p q u v : K) :
    shp i p q u v (.inr (.inl j)) = if j = i then q else 0 := by
  simp [shp, Pi.single_apply]

theorem shp_apply_u (i : Fin (m + 1)) (p q u v : K) : shp i p q u v (.inr (.inr 0)) = u := by
  simp [shp, Pi.single_apply]

theorem shp_apply_v (i : Fin (m + 1)) (p q u v : K) : shp i p q u v (.inr (.inr 1)) = v := by
  simp [shp, Pi.single_apply]

theorem Q_shp (b c : K) (i : Fin (m + 1)) (p q u v : K) :
    Q (m + 1) K b c (shp i p q u v) = p * q + (u ^ 2 + b * u * v + c * v ^ 2) := by
  unfold Q CFSG.MatrixModel.minusQuadCore
  rw [Finset.sum_eq_single i]
  · simp only [shp_apply_e, shp_apply_f, shp_apply_u, shp_apply_v, if_true]; ring
  · intro j _ hj
    simp [shp_apply_e, shp_apply_f, hj]
  · simp

theorem Bf_shp (b c : K) (y : Idx (m + 1) → K) (i : Fin (m + 1)) (p q u v : K) :
    Bf b c y (shp i p q u v) = y (.inl i) * q + y (.inr (.inl i)) * p +
      (2 * (y (.inr (.inr 0)) * u) + b * (y (.inr (.inr 0)) * v + y (.inr (.inr 1)) * u) +
        2 * c * (y (.inr (.inr 1)) * v)) := by
  unfold Bf
  rw [Finset.sum_eq_single i]
  · simp only [shp_apply_e, shp_apply_f, shp_apply_u, shp_apply_v, if_true]
  · intro j _ hj
    simp [shp_apply_e, shp_apply_f, hj]
  · simp

theorem shp_isW {i : Fin (m + 1)} (hi : i ≠ 0) (p q u v : K) : IsW (shp i p q u v) := by
  constructor
  · rw [shp_apply_e]; simp [hi.symm]
  · rw [shp_apply_f]; simp [hi.symm]

/-- Nondegeneracy of the polar form on the anisotropic plane. -/
theorem aniso_nondeg [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (u v : K)
    (h1 : 2 * u + b * v = 0) (h2 : b * u + 2 * c * v = 0) : u = 0 ∧ v = 0 := by
  have hdet : 4 * c - b ^ 2 ≠ 0 := by
    intro hd
    by_cases h2K : (2 : K) = 0
    · have h4 : (4 : K) = 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this, h2K]; ring
      have hb : b ^ 2 = 0 := by rw [h4] at hd; linear_combination -hd
      have hb0 : b = 0 := pow_eq_zero_iff (two_ne_zero' ℕ) |>.1 hb
      have hinj : Function.Injective (fun s : K => s ^ 2) := by
        intro s t hst
        have h0 : (s - t) ^ 2 = 0 := by
          simp only at hst
          linear_combination hst + (t ^ 2 - s * t) * h2K
        exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero' ℕ) |>.1 h0)
      obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.1 hinj (-c)
      exact hbc s (by simp only at hs; rw [hb0]; linear_combination hs)
    · apply hbc (-b / 2)
      have e : (-b / 2) ^ 2 + b * (-b / 2) + c = (4 * c - b ^ 2) / 4 := by
        have h4 : (4 : K) ≠ 0 := by
          have : (4 : K) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero h2K h2K
        field_simp
        ring
      rw [e, hd]; simp
  constructor
  · apply (mul_eq_zero.1 (show (4 * c - b ^ 2) * u = 0 by linear_combination (2 * c) * h1 - b * h2)).resolve_left hdet
  · apply (mul_eq_zero.1 (show (4 * c - b ^ 2) * v = 0 by linear_combination (-b) * h1 + 2 * h2)).resolve_left hdet

theorem exists_sing_W [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hm : 1 ≤ m)
    (y : Idx (m + 1) → K) (hy : IsW y) (hy0 : y ≠ 0) :
    ∃ w₀ : Idx (m + 1) → K, IsW w₀ ∧ Q (m + 1) K b c w₀ = 0 ∧ Bf b c y w₀ ≠ 0 := by
  by_cases hA : ∃ i : Fin (m + 1), i ≠ 0 ∧ y (.inl i) ≠ 0
  · obtain ⟨i, hi, hyi⟩ := hA
    refine ⟨shp i 0 1 0 0, shp_isW hi _ _ _ _, ?_, ?_⟩
    · rw [Q_shp]; ring
    · rw [Bf_shp]; simpa using hyi
  by_cases hB : ∃ i : Fin (m + 1), i ≠ 0 ∧ y (.inr (.inl i)) ≠ 0
  · obtain ⟨i, hi, hyi⟩ := hB
    refine ⟨shp i 1 0 0 0, shp_isW hi _ _ _ _, ?_, ?_⟩
    · rw [Q_shp]; ring
    · rw [Bf_shp]; simpa using hyi
  push Not at hA hB
  have hE : ∀ i, y (.inl i) = 0 := fun i => by
    by_cases hi : i = 0
    · subst hi; exact hy.1
    · exact hA i hi
  have hF : ∀ i, y (.inr (.inl i)) = 0 := fun i => by
    by_cases hi : i = 0
    · subst hi; exact hy.2
    · exact hB i hi
  have hAne : y (.inr (.inr 0)) ≠ 0 ∨ y (.inr (.inr 1)) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hy0
    funext p
    rcases p with i | i | j
    · exact hE i
    · exact hF i
    · fin_cases j
      · exact hcon.1
      · exact hcon.2
  have hi1 : i1 hm ≠ 0 := i1_ne hm
  by_cases h1 : 2 * y (.inr (.inr 0)) + b * y (.inr (.inr 1)) = 0
  · by_cases h2 : b * y (.inr (.inr 0)) + 2 * c * y (.inr (.inr 1)) = 0
    · exfalso
      obtain ⟨e1, e2⟩ := aniso_nondeg b c hbc _ _ h1 h2
      rcases hAne with h | h
      · exact h e1
      · exact h e2
    · refine ⟨shp (i1 hm) 1 (-c) 0 1, shp_isW hi1 _ _ _ _, ?_, ?_⟩
      · rw [Q_shp]; ring
      · rw [Bf_shp, hE, hF]
        intro h; apply h2; linear_combination h
  · refine ⟨shp (i1 hm) 1 (-1) 1 0, shp_isW hi1 _ _ _ _, ?_, ?_⟩
    · rw [Q_shp]; ring
    · rw [Bf_shp, hE, hF]
      intro h; apply h1; linear_combination h

theorem Bf_partner (b c : K) (x w : Idx (m + 1) → K) :
    Bf b c x (F0 m + w - Q (m + 1) K b c w • E0 m) =
      x (.inl 0) + Bf b c x w - Q (m + 1) K b c w * x (.inr (.inl 0)) := by
  rw [Bf_sub_right, Bf_add_right, Bf_smul_right, Bf_F0_right, Bf_E0_right]

theorem exists_w_pivot [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hm : 1 ≤ m)
    (x : Idx (m + 1) → K) (hxq : Q (m + 1) K b c x = 0) (hxl : ∀ r : K, x ≠ r • E0 m) :
    ∃ w : Idx (m + 1) → K, IsW w ∧ Bf b c x (F0 m + w - Q (m + 1) K b c w • E0 m) = 1 := by
  by_cases hy : strip x = 0
  · -- `x = xₑ E₀ + x_f F₀`
    have hxd := decomp x
    rw [hy, add_zero] at hxd
    have hQx := Q_strip b c x
    have hQ0 : Q (m + 1) K b c (0 : Idx (m + 1) → K) = 0 := by
      have := Q_smul (b := b) (c := c) (0 : K) (0 : Idx (m + 1) → K); simpa using this
    rw [hy, hQ0, hxq] at hQx
    have hxf : x (.inr (.inl 0)) ≠ 0 := by
      intro h0
      apply hxl (x (.inl 0))
      have h5 := hxd
      rw [h0, zero_smul, add_zero] at h5
      exact h5
    have hxe : x (.inl 0) = 0 := by
      rcases mul_eq_zero.1 (show x (.inl 0) * x (.inr (.inl 0)) = 0 by simpa using hQx.symm) with h | h
      · exact h
      · exact absurd h hxf
    obtain ⟨w, hw, hQw⟩ := exists_W_Q b c hm (-(x (.inr (.inl 0)))⁻¹)
    refine ⟨w, hw, ?_⟩
    rw [Bf_partner, Bf_W b c x hw, hy, Bf_zero_left, hxe, hQw]
    field_simp
    ring
  · obtain ⟨w₀, hw₀, hQ₀, hB₀⟩ := exists_sing_W b c hbc hm (strip x) (IsW.strip x) hy
    set δ := Bf b c (strip x) w₀ with hδ
    refine ⟨((1 - x (.inl 0)) / δ) • w₀, hw₀.smul _, ?_⟩
    rw [Bf_partner, Bf_W b c x (hw₀.smul _), Bf_smul_right, Q_smul, hQ₀]
    rw [← hδ]
    field_simp
    ring

theorem pivot_exists [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hK : 3 ≤ Nat.card K) (hm : 1 ≤ m) (g : GL (Idx (m + 1)) K) (hgI : g ∈ IsoG (Q (m + 1) K b c))
    (hg : g ∉ CFSG.Open.StatedScalars (Idx (m + 1)) K) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), Bf b c (act (k * g * k⁻¹) (E0 m)) (F0 m) = 1 := by
  obtain ⟨e, he0, heq, hne⟩ := exists_noteigen hm b c g hg
  obtain ⟨k₁, hk₁, hk₁e⟩ := trans_singular b c hbc hK hm e he0 heq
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
