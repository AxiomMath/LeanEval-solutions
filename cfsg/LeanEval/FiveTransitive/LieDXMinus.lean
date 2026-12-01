module

public import LeanEval.FiveTransitive.LieDXRefl
public import LeanEval.FiveTransitive.LieDXInst

public section

/-! The minus-type Levi family: `W = H^m ⊥ X` (`X` the anisotropic plane `x² + bxy + cy²`),
characteristic `2`, with the Eichler `SL₂`'s attached to `(e_i, f_i, ε₁)` and `(e_i, f_i, ε₁ + (b/c) ε₂)`. -/

namespace CFSG.Applications.LeanEval.FiveTransitive.DX

open QuadraticMap Matrix CFSG.LieType.Universal.Spin CFSG.Applications.LeanEval.FiveTransitive.BX
  CFSG.Applications.LeanEval.FiveTransitive.SL2 CFSG.Applications.LeanEval.FiveTransitive

variable {K : Type} [Field K] {m : ℕ}

/-- The space `W = H^m ⊥ X`. -/
abbrev WM (K : Type) (m : ℕ) := Fin m ⊕ Fin m ⊕ Fin 2 → K

/-- Its quadratic form. -/
@[expose] noncomputable def QM (m : ℕ) (K : Type) [Field K] (b c : K) : QuadraticForm K (WM K m) :=
  quadMinus (m + 1) K b c

theorem QM_apply (b c : K) (v : WM K m) :
    QM m K b c v = ∑ i, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inr 0)) ^ 2 +
      b * v (.inr (.inr 0)) * v (.inr (.inr 1)) + c * v (.inr (.inr 1)) ^ 2 :=
  quadMinus_apply (m + 1) K b c v

theorem polar_QM_e (b c : K) (v : WM K m) (j : Fin m) :
    polar (QM m K b c) v (Pi.single (.inl j) 1) = v (.inr (.inl j)) :=
  polar_quadMinus_single_inl (m + 1) K b c v j

theorem polar_QM_f (b c : K) (v : WM K m) (j : Fin m) :
    polar (QM m K b c) v (Pi.single (.inr (.inl j)) 1) = v (.inl j) :=
  polar_quadMinus_single_inr_inl (m + 1) K b c v j

theorem polar_QM_e1 (b c : K) (v : WM K m) :
    polar (QM m K b c) v (Pi.single (.inr (.inr 0)) 1) = 2 * v (.inr (.inr 0)) + b * v (.inr (.inr 1)) :=
  polar_quadMinus_single_inr_inr_zero (m + 1) K b c v

theorem polar_QM_e2 (b c : K) (v : WM K m) :
    polar (QM m K b c) v (Pi.single (.inr (.inr 1)) 1) =
      b * v (.inr (.inr 0)) + 2 * c * v (.inr (.inr 1)) :=
  polar_quadMinus_single_inr_inr_one (m + 1) K b c v


section Vec

variable (b c : K)

@[expose] def evM (i : Fin m) : WM K m := Pi.single (.inl i) 1
@[expose] def fvM (i : Fin m) : WM K m := Pi.single (.inr (.inl i)) 1
@[expose] def eps1 : WM K m := Pi.single (.inr (.inr 0)) 1
@[expose] def eps2 : WM K m := Pi.single (.inr (.inr 1)) 1
@[expose] def xi2 : WM K m := eps1 + (b / c) • eps2

theorem Q_evM (i : Fin m) : QM m K b c (evM i) = 0 := by
  rw [QM_apply]
  simp [evM, Pi.single_apply]

theorem Q_fvM (i : Fin m) : QM m K b c (fvM i) = 0 := by
  rw [QM_apply]
  simp [fvM, Pi.single_apply]

theorem Q_eps1 : QM m K b c eps1 = 1 := by
  rw [QM_apply]
  simp [eps1, Pi.single_apply]

theorem Q_xi2 (h2 : (2 : K) = 0) (hc : c ≠ 0) : QM m K b c (xi2 b c) = 1 := by
  rw [QM_apply]
  simp [xi2, eps1, eps2, Pi.single_apply]
  field_simp
  linear_combination (b ^ 2) * h2

theorem polar_evM_fvM (i : Fin m) : polar (QM m K b c) (evM i) (fvM i) = 1 := by
  unfold fvM; rw [polar_QM_f]; simp [evM]

end Vec


section Eich

variable (b c : K)

/-- Eichler data `(e_i, f_i, ε₁)`. -/
@[expose] noncomputable def E1 (i : Fin m) : EichData (QM m K b c) where
  e := evM i
  f := fvM i
  ξ := eps1
  he := Q_evM b c i
  hf := Q_fvM b c i
  hef := polar_evM_fvM b c i
  hξe := by unfold evM; rw [polar_QM_e]; simp [eps1]
  hξf := by unfold fvM; rw [polar_QM_f]; simp [eps1]
  hξ := Q_eps1 b c

/-- Eichler data `(e_i, f_i, ε₁ + (b/c) ε₂)`. -/
@[expose] noncomputable def E2 (h2 : (2 : K) = 0) (hc : c ≠ 0) (i : Fin m) : EichData (QM m K b c) where
  e := evM i
  f := fvM i
  ξ := xi2 b c
  he := Q_evM b c i
  hf := Q_fvM b c i
  hef := polar_evM_fvM b c i
  hξe := by unfold evM; rw [polar_QM_e]; simp [xi2, eps1, eps2, Pi.single_apply]
  hξf := by unfold fvM; rw [polar_QM_f]; simp [xi2, eps1, eps2, Pi.single_apply]
  hξ := Q_xi2 b c h2 hc

end Eich


section Irr

variable {b c : K} (S : Submodule K (WM K m))

theorem polar_w_eps1 (h2 : (2 : K) = 0) (w : WM K m) :
    polar (QM m K b c) w eps1 = b * w (.inr (.inr 1)) := by
  unfold eps1; rw [polar_QM_e1]
  linear_combination (w (.inr (.inr 0))) * h2

theorem polar_w_eps2 (h2 : (2 : K) = 0) (w : WM K m) :
    polar (QM m K b c) w eps2 = b * w (.inr (.inr 0)) := by
  unfold eps2; rw [polar_QM_e2]
  linear_combination (c * w (.inr (.inr 1))) * h2

theorem polar_w_evM (w : WM K m) (i : Fin m) :
    polar (QM m K b c) w (evM i) = w (.inr (.inl i)) := by
  unfold evM; rw [polar_QM_e]

theorem polar_w_fvM (w : WM K m) (i : Fin m) :
    polar (QM m K b c) w (fvM i) = w (.inl i) := by
  unfold fvM; rw [polar_QM_f]

theorem polar_w_xi2 (h2 : (2 : K) = 0) (w : WM K m) :
    polar (QM m K b c) w (xi2 b c) = b * w (.inr (.inr 1)) + (b / c) * (b * w (.inr (.inr 0))) := by
  unfold xi2
  rw [polar_add_right, polar_smul_right, polar_w_eps1 h2, polar_w_eps2 h2]; simp only [smul_eq_mul]

theorem U1p (h2 : (2 : K) = 0) (hS1 : ∀ i γ, ∀ w ∈ S, (E1 b c i).eHom h2 γ w ∈ S) (i : Fin m) {w : WM K m} (hw : w ∈ S) :
    (b * w (.inr (.inr 1)) + w (.inr (.inl i))) • evM i + w (.inr (.inl i)) • (eps1 : WM K m) ∈ S := by
  have h := S.sub_mem (hS1 i (tU 1) w hw) hw
  rw [EichData.eHom_tU] at h
  have e1 : polar (QM m K b c) w (E1 b c i).ξ = b * w (.inr (.inr 1)) := polar_w_eps1 h2 w
  have e2 : polar (QM m K b c) w (E1 b c i).e = w (.inr (.inl i)) := polar_w_evM w i
  rw [e1, e2] at h
  convert h using 1
  show _ = (w + _ • evM i + _ • eps1) - w
  module



theorem U1m (h2 : (2 : K) = 0) (hS1 : ∀ i γ, ∀ w ∈ S, (E1 b c i).eHom h2 γ w ∈ S) (i : Fin m)
    {w : WM K m} (hw : w ∈ S) :
    (w (.inl i) + b * w (.inr (.inr 1))) • fvM i + w (.inl i) • (eps1 : WM K m) ∈ S := by
  have h := S.sub_mem (hS1 i (tL 1) w hw) hw
  rw [EichData.eHom_tL] at h
  have e1 : polar (QM m K b c) w (E1 b c i).ξ = b * w (.inr (.inr 1)) := polar_w_eps1 h2 w
  have e2 : polar (QM m K b c) w (E1 b c i).f = w (.inl i) := polar_w_fvM w i
  rw [e1, e2] at h
  convert h using 1
  show _ = (w + _ • fvM i + _ • eps1) - w
  module

theorem U2p (h2 : (2 : K) = 0) (hc : c ≠ 0) (hS2 : ∀ i γ, ∀ w ∈ S, (E2 b c h2 hc i).eHom h2 γ w ∈ S)
    (i : Fin m) {w : WM K m} (hw : w ∈ S) :
    (b * w (.inr (.inr 1)) + (b / c) * (b * w (.inr (.inr 0))) + w (.inr (.inl i))) • evM i +
      w (.inr (.inl i)) • (xi2 b c : WM K m) ∈ S := by
  have h := S.sub_mem (hS2 i (tU 1) w hw) hw
  rw [EichData.eHom_tU] at h
  have e1 : polar (QM m K b c) w (E2 b c h2 hc i).ξ =
      b * w (.inr (.inr 1)) + (b / c) * (b * w (.inr (.inr 0))) := polar_w_xi2 h2 w
  have e2 : polar (QM m K b c) w (E2 b c h2 hc i).e = w (.inr (.inl i)) := polar_w_evM w i
  rw [e1, e2] at h
  convert h using 1
  show _ = (w + _ • evM i + _ • xi2 b c) - w
  module

theorem U2m (h2 : (2 : K) = 0) (hc : c ≠ 0) (hS2 : ∀ i γ, ∀ w ∈ S, (E2 b c h2 hc i).eHom h2 γ w ∈ S)
    (i : Fin m) {w : WM K m} (hw : w ∈ S) :
    (w (.inl i) + (b * w (.inr (.inr 1)) + (b / c) * (b * w (.inr (.inr 0))))) • fvM i +
      w (.inl i) • (xi2 b c : WM K m) ∈ S := by
  have h := S.sub_mem (hS2 i (tL 1) w hw) hw
  rw [EichData.eHom_tL] at h
  have e1 : polar (QM m K b c) w (E2 b c h2 hc i).ξ =
      b * w (.inr (.inr 1)) + (b / c) * (b * w (.inr (.inr 0))) := polar_w_xi2 h2 w
  have e2 : polar (QM m K b c) w (E2 b c h2 hc i).f = w (.inl i) := polar_w_fvM w i
  rw [e1, e2] at h
  convert h using 1
  show _ = (w + _ • fvM i + _ • xi2 b c) - w
  module

theorem S_cancel {l : K} (hl : l ≠ 0) (s t : K) (u v : WM K m)
    (h : (l * s) • u + (l * t) • v ∈ S) : s • u + t • v ∈ S := by
  have := S.smul_mem l⁻¹ h
  convert this using 1
  rw [smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hl, one_mul, one_mul]

theorem Vp (h2 : (2 : K) = 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hS1 : ∀ i γ, ∀ w ∈ S, (E1 b c i).eHom h2 γ w ∈ S)
    (hS2 : ∀ i γ, ∀ w ∈ S, (E2 b c h2 hc i).eHom h2 γ w ∈ S) (i : Fin m) {w : WM K m} (hw : w ∈ S) :
    (b * w (.inr (.inr 0))) • evM i + w (.inr (.inl i)) • (eps2 : WM K m) ∈ S := by
  have h := S.sub_mem (U1p S h2 hS1 i hw) (U2p S h2 hc hS2 i hw)
  have hl : -(b / c) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hb hc)
  apply S_cancel S hl
  convert h using 1
  simp only [xi2]
  module

theorem Vm (h2 : (2 : K) = 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hS1 : ∀ i γ, ∀ w ∈ S, (E1 b c i).eHom h2 γ w ∈ S)
    (hS2 : ∀ i γ, ∀ w ∈ S, (E2 b c h2 hc i).eHom h2 γ w ∈ S) (i : Fin m) {w : WM K m} (hw : w ∈ S) :
    (b * w (.inr (.inr 0))) • fvM i + w (.inl i) • (eps2 : WM K m) ∈ S := by
  have h := S.sub_mem (U1m S h2 hS1 i hw) (U2m S h2 hc hS2 i hw)
  have hl : -(b / c) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hb hc)
  apply S_cancel S hl
  convert h using 1
  simp only [xi2]
  module



section Irr2

variable {b c : K} (S : Submodule K (WM K m)) (h2 : (2 : K) = 0) (hb : b ≠ 0) (hc : c ≠ 0)
  (hS1 : ∀ i γ, ∀ w ∈ S, (E1 b c i).eHom h2 γ w ∈ S)
  (hS2 : ∀ i γ, ∀ w ∈ S, (E2 b c h2 hc i).eHom h2 γ w ∈ S)

include hb hS1 hS2 in
theorem eps2_mem (hm : 1 ≤ m) {w : WM K m} (hw : w ∈ S) (hne : w ≠ 0) : (eps2 : WM K m) ∈ S := by
  let i0 : Fin m := ⟨0, hm⟩
  by_cases hx : w (.inr (.inr 0)) ≠ 0
  · have h1 := Vp S h2 hb hc hS1 hS2 i0 hw
    have h3 := Vm S h2 hb hc hS1 hS2 i0 h1
    have h4 : (b * w (.inr (.inr 0))) • (eps2 : WM K m) ∈ S := by
      convert h3 using 1
      simp [evM, eps2, Pi.single_apply]
    exact (S.smul_mem _ h4) |> fun h => by
      convert h using 1
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hb hx), one_smul]
  · push Not at hx
    by_cases hd : ∃ i, w (.inr (.inl i)) ≠ 0
    · obtain ⟨i, hi⟩ := hd
      have h1 := Vp S h2 hb hc hS1 hS2 i hw
      rw [hx, mul_zero, zero_smul, zero_add] at h1
      have := S.smul_mem (w (.inr (.inl i)))⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hi, one_smul] at this
    · push Not at hd
      by_cases ha : ∃ i, w (.inl i) ≠ 0
      · obtain ⟨i, hi⟩ := ha
        have h1 := Vm S h2 hb hc hS1 hS2 i hw
        rw [hx, mul_zero, zero_smul, zero_add] at h1
        have := S.smul_mem (w (.inl i))⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hi, one_smul] at this
      · push Not at ha
        have hy : w (.inr (.inr 1)) ≠ 0 := by
          intro hy
          apply hne
          funext z
          rcases z with i | i | k
          · exact ha i
          · exact hd i
          · fin_cases k
            · exact hx
            · exact hy
        have hw' : w = w (.inr (.inr 1)) • (eps2 : WM K m) := by
          funext z
          rcases z with i | i | k
          · simp [eps2, ha i]
          · simp [eps2, hd i]
          · fin_cases k
            · simp [eps2, hx]
            · simp [eps2]
        rw [hw'] at hw
        have := S.smul_mem (w (.inr (.inr 1)))⁻¹ hw
        rwa [smul_smul, inv_mul_cancel₀ hy, one_smul] at this



include hb hS1 hS2 in
theorem minus_irr (hm : 1 ≤ m) (hne : S ≠ ⊥) : S = ⊤ := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h2m := eps2_mem S h2 hb hc hS1 hS2 hm hw hw0
  have hev : ∀ i, (evM i : WM K m) ∈ S := fun i => by
    have h := U1p S h2 hS1 i h2m
    have h' : b • (evM i : WM K m) ∈ S := by
      convert h using 1
      simp [eps2, eps1, Pi.single_apply]
    have := S.smul_mem b⁻¹ h'
    rwa [smul_smul, inv_mul_cancel₀ hb, one_smul] at this
  have heps1 : ∀ i, (eps1 : WM K m) ∈ S := fun i => by
    have h := U1m S h2 hS1 i (hev i)
    have h' : (fvM i + eps1 : WM K m) ∈ S := by
      convert h using 1
      simp [evM, fvM, eps1, Pi.single_apply]
    have h3 := U1p S h2 hS1 i h'
    have h4 : (evM i + eps1 : WM K m) ∈ S := by
      convert h3 using 1
      simp [evM, fvM, eps1, Pi.single_apply]
    simpa using S.sub_mem h4 (hev i)
  have hfv : ∀ i, (fvM i : WM K m) ∈ S := fun i => by
    have h := U1m S h2 hS1 i (hev i)
    have h' : (fvM i + eps1 : WM K m) ∈ S := by
      convert h using 1
      simp [evM, fvM, eps1, Pi.single_apply]
    simpa using S.sub_mem h' (heps1 i)
  have hall : ∀ z : Fin m ⊕ Fin m ⊕ Fin 2, (Pi.single z 1 : WM K m) ∈ S := by
    intro z
    rcases z with i | i | k
    · exact hev i
    · exact hfv i
    · fin_cases k
      · exact heps1 ⟨0, hm⟩
      · exact h2m
  rw [eq_top_iff]
  intro v _
  have : v = ∑ z, v z • (Pi.single z 1 : WM K m) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun z _ => S.smul_mem _ (hall z)

end Irr2

end Irr

end CFSG.Applications.LeanEval.FiveTransitive.DX
