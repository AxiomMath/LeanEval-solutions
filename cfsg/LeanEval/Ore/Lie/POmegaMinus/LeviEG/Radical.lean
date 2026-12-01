module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Torus

/-!
# The two Siegel radicals `R = {E(f₀,w)}` and `R' = {E(e₀,w)}` and their conjugation by Levi elements
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- `w ⊥ ⟨e₀, f₀⟩`. -/
@[expose] def IsW (w : Idx (m + 1) → K) : Prop := w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0

theorem IsW.zero : IsW (0 : Idx (m + 1) → K) := ⟨rfl, rfl⟩

theorem IsW.add {w w' : Idx (m + 1) → K} (h : IsW w) (h' : IsW w') : IsW (w + w') :=
  ⟨by simp [h.1, h'.1], by simp [h.2, h'.2]⟩

theorem IsW.neg {w : Idx (m + 1) → K} (h : IsW w) : IsW (-w) :=
  ⟨by simp [h.1], by simp [h.2]⟩

theorem IsW.smul {w : Idx (m + 1) → K} (r : K) (h : IsW w) : IsW (r • w) :=
  ⟨by simp [h.1], by simp [h.2]⟩

theorem IsW.strip (x : Idx (m + 1) → K) : IsW (strip x) := ⟨strip_e0 x, strip_f0 x⟩

theorem Bf_E0_W (b c : K) {w : Idx (m + 1) → K} (h : IsW w) : Bf b c (E0 m) w = 0 :=
  Bf_E0_strip b c w h.2

theorem Bf_F0_W (b c : K) {w : Idx (m + 1) → K} (h : IsW w) : Bf b c (F0 m) w = 0 :=
  Bf_F0_strip b c w h.1

/-- `zup` is injective on `W`: applying to `f₀` recovers `w`. -/
theorem zup_inj (b c : K) {w w' : Idx (m + 1) → K} (h : IsW w) (h' : IsW w')
    (e : zup b c w h = zup b c w' h') : w = w' := by
  have := congrArg (fun g => act g (F0 m)) e
  simp only [zup, act_eichGL, eichFun_E0_F0 b c w h.1, eichFun_E0_F0 b c w' h'.1] at this
  have hz := congrFun this
  funext k
  have := hz k
  rcases k with i | i | j
  · by_cases hi : i = 0
    · subst hi; simp [h.1, h'.1]
    · simpa [F0, E0, Pi.single_apply, hi] using this
  · by_cases hi : i = 0
    · subst hi; simp [h.2, h'.2]
    · simpa [F0, E0, Pi.single_apply, hi] using this
  · simpa [F0, E0, Pi.single_apply] using this

theorem zlow_inj (b c : K) {w w' : Idx (m + 1) → K} (h : IsW w) (h' : IsW w')
    (e : zlow b c w h = zlow b c w' h') : w = w' := by
  have := congrArg (fun g => act g (E0 m)) e
  simp only [zlow, act_eichGL, eichFun_F0_E0 b c w h.2, eichFun_F0_E0 b c w' h'.2] at this
  have hz := congrFun this
  funext k
  have := hz k
  rcases k with i | i | j
  · by_cases hi : i = 0
    · subst hi; simp [h.1, h'.1]
    · simpa [F0, E0, Pi.single_apply, hi] using this
  · by_cases hi : i = 0
    · subst hi; simp [h.2, h'.2]
    · simpa [F0, E0, Pi.single_apply, hi] using this
  · simpa [F0, E0, Pi.single_apply] using this

theorem zup_mul (b c : K) {w w' : Idx (m + 1) → K} (h : IsW w) (h' : IsW w') :
    zup b c w h * zup b c w' h' = zup b c (w + w') (h.add h') := by
  unfold zup
  exact eichGL_mul b c (E0 m) w w' (Q_E0 b c) _ _ _

theorem zlow_mul (b c : K) {w w' : Idx (m + 1) → K} (h : IsW w) (h' : IsW w') :
    zlow b c w h * zlow b c w' h' = zlow b c (w + w') (h.add h') := by
  unfold zlow
  exact eichGL_mul b c (F0 m) w w' (Q_F0 b c) _ _ _

theorem zup_zero (b c : K) : zup b c (0 : Idx (m + 1) → K) IsW.zero = 1 := by
  unfold zup; exact eichGL_zero b c _ _ _

theorem zlow_zero (b c : K) : zlow b c (0 : Idx (m + 1) → K) IsW.zero = 1 := by
  unfold zlow; exact eichGL_zero b c _ _ _

/-- The radical `{E(e₀,w)}`. -/
@[expose] def Rup (m : ℕ) (b c : K) : Subgroup (GL (Idx (m + 1)) K) where
  carrier := {g | ∃ w, ∃ hw : IsW w, g = zup b c w hw}
  one_mem' := ⟨0, IsW.zero, (zup_zero b c).symm⟩
  mul_mem' := by
    rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    exact ⟨w + w', hw.add hw', zup_mul b c hw hw'⟩
  inv_mem' := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨-w, hw.neg, ?_⟩
    exact zup_inv b c w hw hw.neg

/-- The opposite radical `{E(f₀,w)}`. -/
@[expose] def Rlow (m : ℕ) (b c : K) : Subgroup (GL (Idx (m + 1)) K) where
  carrier := {g | ∃ w, ∃ hw : IsW w, g = zlow b c w hw}
  one_mem' := ⟨0, IsW.zero, (zlow_zero b c).symm⟩
  mul_mem' := by
    rintro _ _ ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    exact ⟨w + w', hw.add hw', zlow_mul b c hw hw'⟩
  inv_mem' := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨-w, hw.neg, ?_⟩
    exact zlow_inv b c w hw hw.neg

theorem zup_mem_Rup (b c : K) {w : Idx (m + 1) → K} (hw : IsW w) : zup b c w hw ∈ Rup m b c :=
  ⟨w, hw, rfl⟩

theorem zlow_mem_Rlow (b c : K) {w : Idx (m + 1) → K} (hw : IsW w) : zlow b c w hw ∈ Rlow m b c :=
  ⟨w, hw, rfl⟩

/-! ### Levi elements -/

/-- `k` is an isometry scaling `e₀` by `α` and `f₀` by `α⁻¹`. -/
@[expose] def Lev (b c : K) (α : Kˣ) (k : GL (Idx (m + 1)) K) : Prop :=
  k ∈ IsoG (Q (m + 1) K b c) ∧ act k (E0 m) = (α : K) • E0 m ∧
    act k (F0 m) = ((α⁻¹ : Kˣ) : K) • F0 m

theorem Lev.inv {b c : K} {α : Kˣ} {k : GL (Idx (m + 1)) K} (h : Lev b c α k) :
    Lev b c α⁻¹ k⁻¹ := by
  refine ⟨(IsoG _).inv_mem h.1, ?_, ?_⟩
  · have := act_inv_act k (E0 m)
    rw [h.2.1, act_smul] at this
    have hα : (α : K) ≠ 0 := α.ne_zero
    calc act k⁻¹ (E0 m) = ((α⁻¹ : Kˣ) : K) • ((α : K) • act k⁻¹ (E0 m)) := by
          rw [smul_smul]; simp
      _ = _ := by rw [this]
  · have := act_inv_act k (F0 m)
    rw [h.2.2, act_smul] at this
    have hα : (α : K) ≠ 0 := α.ne_zero
    calc act k⁻¹ (F0 m) = ((α : K)) • ((((α⁻¹ : Kˣ) : K)) • act k⁻¹ (F0 m)) := by
          rw [smul_smul]; simp
      _ = _ := by rw [this]; simp

theorem Lev.mul {b c : K} {α β : Kˣ} {k l : GL (Idx (m + 1)) K} (hk : Lev b c α k)
    (hl : Lev b c β l) : Lev b c (α * β) (k * l) := by
  refine ⟨(IsoG _).mul_mem hk.1 hl.1, ?_, ?_⟩
  · rw [act_mul, hl.2.1, act_smul, hk.2.1, smul_smul]; simp [mul_comm]
  · rw [act_mul, hl.2.2, act_smul, hk.2.2, smul_smul]; simp [mul_comm]

theorem Lev.one (b c : K) : Lev (m := m) b c 1 1 := by
  refine ⟨(IsoG _).one_mem, ?_, ?_⟩ <;> simp [act_one]

theorem Lev.W {b c : K} {α : Kˣ} {k : GL (Idx (m + 1)) K} (h : Lev b c α k)
    {w : Idx (m + 1) → K} (hw : IsW w) : IsW (act k w) := by
  have hα : (α : K) ≠ 0 := α.ne_zero
  constructor
  · have e1 : Bf b c (act k w) (F0 m) = (α : K) * Bf b c w (F0 m) := by
      have h1 := Bf_act_of_mem (b := b) (c := c) h.1 w (F0 m)
      rw [h.2.2, Bf_smul_right] at h1
      have : Bf b c (act k w) (F0 m) = (α : K) * (((α⁻¹ : Kˣ) : K) * Bf b c (act k w) (F0 m)) := by
        rw [← mul_assoc]; simp
      rw [this, h1]
    rw [Bf_F0_right, Bf_F0_right] at e1
    rw [e1, hw.1, mul_zero]
  · have e1 : Bf b c (act k w) (E0 m) = ((α⁻¹ : Kˣ) : K) * Bf b c w (E0 m) := by
      have h1 := Bf_act_of_mem (b := b) (c := c) h.1 w (E0 m)
      rw [h.2.1, Bf_smul_right] at h1
      have : Bf b c (act k w) (E0 m) = ((α⁻¹ : Kˣ) : K) * ((α : K) * Bf b c (act k w) (E0 m)) := by
        rw [← mul_assoc]; simp
      rw [this, h1]
    rw [Bf_E0_right, Bf_E0_right] at e1
    rw [e1, hw.2, mul_zero]

theorem zup_congr (b c : K) {w w' : Idx (m + 1) → K} (hw : IsW w) (hw' : IsW w') (e : w = w') :
    zup b c w hw = zup b c w' hw' := by subst e; rfl

theorem zlow_congr (b c : K) {w w' : Idx (m + 1) → K} (hw : IsW w) (hw' : IsW w') (e : w = w') :
    zlow b c w hw = zlow b c w' hw' := by subst e; rfl

/-- Conjugating the upper radical by a Levi element. -/
theorem Lev_conj_zup {b c : K} {α : Kˣ} {k : GL (Idx (m + 1)) K} (h : Lev b c α k)
    {w : Idx (m + 1) → K} (hw : IsW w) :
    k * zup b c w hw * k⁻¹ = zup b c ((α : K) • act k w) ((h.W hw).smul _) := by
  have h1 := conj_eichGL' b c h.1 (E0 m) w (Q_E0 b c) (Bf_E0_W b c hw)
    (by rw [h.2.1, Q_smul, Q_E0, mul_zero])
    (by rw [h.2.1, Bf_smul_left, Bf_E0_W b c (h.W hw), mul_zero])
  unfold zup
  rw [h1]
  have h2 : act k (E0 m) = (α : K) • E0 m := h.2.1
  have h3 := eichGL_smul_left b c (α : K) (E0 m) (act k w) (Q_E0 b c) (Bf_E0_W b c (h.W hw))
    (by rw [Q_smul, Q_E0, mul_zero]) (by rw [Bf_smul_left, Bf_E0_W b c (h.W hw), mul_zero])
    (by rw [Bf_smul_right, Bf_E0_W b c (h.W hw), mul_zero])
  have h4 : ∀ (e : Idx (m + 1) → K) (he1 : Q (m + 1) K b c e = 0)
      (he2 : Bf b c e (act k w) = 0), e = (α : K) • E0 m →
      eichGL b c e (act k w) he1 he2 =
        eichGL b c (E0 m) ((α : K) • act k w) (Q_E0 b c) (by
          rw [Bf_smul_right, Bf_E0_W b c (h.W hw), mul_zero]) := by
    intro e he1 he2 hee
    subst hee
    exact h3
  exact h4 _ _ _ h2

/-- Conjugating the lower radical by a Levi element. -/
theorem Lev_conj_zlow {b c : K} {α : Kˣ} {k : GL (Idx (m + 1)) K} (h : Lev b c α k)
    {w : Idx (m + 1) → K} (hw : IsW w) :
    k * zlow b c w hw * k⁻¹ = zlow b c (((α⁻¹ : Kˣ) : K) • act k w) ((h.W hw).smul _) := by
  have hF := h.2.2
  have h1 := conj_eichGL' b c h.1 (F0 m) w (Q_F0 b c) (Bf_F0_W b c hw)
    (by rw [hF, Q_smul, Q_F0, mul_zero])
    (by rw [hF, Bf_smul_left, Bf_F0_W b c (h.W hw), mul_zero])
  unfold zlow
  rw [h1]
  have h3 := eichGL_smul_left b c ((α⁻¹ : Kˣ) : K) (F0 m) (act k w) (Q_F0 b c) (Bf_F0_W b c (h.W hw))
    (by rw [Q_smul, Q_F0, mul_zero]) (by rw [Bf_smul_left, Bf_F0_W b c (h.W hw), mul_zero])
    (by rw [Bf_smul_right, Bf_F0_W b c (h.W hw), mul_zero])
  have h4 : ∀ (e : Idx (m + 1) → K) (he1 : Q (m + 1) K b c e = 0)
      (he2 : Bf b c e (act k w) = 0), e = ((α⁻¹ : Kˣ) : K) • F0 m →
      eichGL b c e (act k w) he1 he2 =
        eichGL b c (F0 m) (((α⁻¹ : Kˣ) : K) • act k w) (Q_F0 b c) (by
          rw [Bf_smul_right, Bf_F0_W b c (h.W hw), mul_zero]) := by
    intro e he1 he2 hee
    subst hee
    exact h3
  exact h4 _ _ _ hF

/-- Normalisation of `Rup` by a Levi element. -/
theorem Lev_normalizes_Rup {b c : K} {α : Kˣ} {k : GL (Idx (m + 1)) K} (h : Lev b c α k) :
    ∀ x ∈ Rup m b c, k⁻¹ * x * k ∈ Rup m b c := by
  rintro _ ⟨w, hw, rfl⟩
  have hi := h.inv
  have := Lev_conj_zup hi hw
  rw [inv_inv] at this
  rw [this]
  exact zup_mem_Rup b c _

theorem Lev_normalizes_Rlow {b c : K} {α : Kˣ} {k : GL (Idx (m + 1)) K} (h : Lev b c α k) :
    ∀ x ∈ Rlow m b c, k⁻¹ * x * k ∈ Rlow m b c := by
  rintro _ ⟨w, hw, rfl⟩
  have hi := h.inv
  have := Lev_conj_zlow hi hw
  rw [inv_inv] at this
  rw [this]
  exact zlow_mem_Rlow b c _

/-- Fixed-point-freeness on `Rup` (centraliser triviality). -/
theorem Lev_centralizer_Rup {b c : K} {α : Kˣ} {k : GL (Idx (m + 1)) K} (h : Lev b c α k)
    (hreg : ∀ w : Idx (m + 1) → K, IsW w → w ≠ 0 → (α : K) • act k w ≠ w) :
    ∀ z ∈ Rup m b c, z * k = k * z → z = 1 := by
  rintro _ ⟨w, hw, rfl⟩ hc
  have h1 := Lev_conj_zup h hw
  have h2 : k * zup b c w hw * k⁻¹ = zup b c w hw := by rw [← hc]; group
  rw [h2] at h1
  have := zup_inj b c hw ((h.W hw).smul _) h1
  by_contra hne
  apply hreg w hw _ this.symm
  rintro rfl
  exact hne (zup_zero b c)

theorem Lev_centralizer_Rlow {b c : K} {α : Kˣ} {k : GL (Idx (m + 1)) K} (h : Lev b c α k)
    (hreg : ∀ w : Idx (m + 1) → K, IsW w → w ≠ 0 → ((α⁻¹ : Kˣ) : K) • act k w ≠ w) :
    ∀ z ∈ Rlow m b c, z * k = k * z → z = 1 := by
  rintro _ ⟨w, hw, rfl⟩ hc
  have h1 := Lev_conj_zlow h hw
  have h2 : k * zlow b c w hw * k⁻¹ = zlow b c w hw := by rw [← hc]; group
  rw [h2] at h1
  have := zlow_inj b c hw ((h.W hw).smul _) h1
  by_contra hne
  apply hreg w hw _ this.symm
  rintro rfl
  exact hne (zlow_zero b c)

end CFSG.LeanEval.Ore.OmegaMinus
