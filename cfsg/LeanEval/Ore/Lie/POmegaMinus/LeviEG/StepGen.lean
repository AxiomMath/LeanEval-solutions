module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Step

/-!
# The Levi–EG step with torus-twisted witnesses

`h = Dt(α)·emb(a)` and `k = Dt(τ)·emb(y)` need only lie in `Ω_{m+1}` (the factors `a`, `y` may be
isometries of `Ω_m`'s ambient group `O_m`, the torus parts compensate the spinor norm).
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.SU3

variable {m : ℕ} {K : Type} [Field K]

theorem conj_of_commute {G : Type*} [Group G] {T X : G} (h : Commute T X) : T * X * T⁻¹ = X := by
  rw [h.eq, mul_inv_cancel_right]

theorem Dt_comm_Dt (α β : Kˣ) : Commute (Dt m K α) (Dt m K β) := by
  show Dt m K α * Dt m K β = Dt m K β * Dt m K α
  rw [Dt_mul, Dt_mul, mul_comm]

theorem step_comm_gen [Finite K] (b c : K) (β : Kˣ) (hβ : β ≠ 1)
    (a y : GL (Idx m) K) (haI : a ∈ IsoG (Q m K b c)) (hyI : y ∈ IsoG (Q m K b c))
    (α τ : Kˣ)
    (hhΩ : Dt m K α * embGL0 m K a ∈ OmegaM (m + 1) K b c)
    (hkΩ : Dt m K τ * embGL0 m K y ∈ OmegaM (m + 1) K b c)
    (n1 : NoEig (a : Matrix (Idx m) (Idx m) K) (α : K))
    (n2 : NoEig (a : Matrix (Idx m) (Idx m) K) ((α⁻¹ : Kˣ) : K))
    {w₁ w₂ : Idx (m + 1) → K} (hw₁ : IsW w₁) (hw₂ : IsW w₂) :
    IsCommIn (OmegaM (m + 1) K b c)
      (zlow b c w₁ hw₁ * embGL0 m K (a * y * a⁻¹ * y⁻¹) * zup b c w₂ hw₂) := by
  haveI : Finite (Matrix (Idx (m + 1)) (Idx (m + 1)) K) :=
    inferInstanceAs (Finite (_ → _ → K))
  set D := Dt m K α with hD
  set T := Dt m K τ with hT
  set A := embGL0 m K a with hA
  set Y := embGL0 m K y with hY
  set h := D * A with hh
  set Kk := T * Y with hKk
  have hLA : Lev b c 1 A := Lev_emb0 b c haI
  have hLY : Lev b c 1 Y := Lev_emb0 b c hyI
  have hLh : Lev b c α h := by
    have := (Lev_Dt (m := m) b c α).mul hLA
    rwa [mul_one] at this
  have hLK : Lev b c τ Kk := by
    have := (Lev_Dt (m := m) b c τ).mul hLY
    rwa [mul_one] at this
  have hLd : Lev b c (τ * α⁻¹ * τ⁻¹) (Kk * h⁻¹ * Kk⁻¹) := (hLK.mul hLh.inv).mul hLK.inv
  have cDA : Commute D A := Dt_comm_emb0 α a
  have cDY : Commute D Y := Dt_comm_emb0 α y
  have cTA : Commute T A := Dt_comm_emb0 τ a
  have cTY : Commute T Y := Dt_comm_emb0 τ y
  have cDT : Commute D T := Dt_comm_Dt α τ
  have hl : embGL0 m K (a * y * a⁻¹ * y⁻¹) = h * Kk * h⁻¹ * Kk⁻¹ := by
    have c3 : Commute D (A * (T * Y) * A⁻¹) :=
      (cDA.mul_right (cDT.mul_right cDY)).mul_right cDA.inv_right
    have e : h * Kk * h⁻¹ * Kk⁻¹ = (D * (A * (T * Y) * A⁻¹) * D⁻¹) * (T * Y)⁻¹ := by
      rw [hh, hKk]; group
    rw [e, conj_of_commute c3]
    have c4 : Commute T (Y * A⁻¹ * Y⁻¹) := (cTY.mul_right cTA.inv_right).mul_right cTY.inv_right
    have e2 : A * (T * Y) * A⁻¹ * (T * Y)⁻¹ = A * (T * (Y * A⁻¹ * Y⁻¹) * T⁻¹) := by group
    rw [e2, conj_of_commute c4]
    simp [hA, hY, map_mul, map_inv, mul_assoc]
  have hkl : Kk * h⁻¹ * Kk⁻¹ = h⁻¹ * embGL0 m K (a * y * a⁻¹ * y⁻¹) := by
    rw [hl]; group
  have actD : ∀ w, IsW w → act D w = w := fun w hw => Dt_fix α w hw
  have actDinv : ∀ w, IsW w → act D⁻¹ w = w := by
    intro w hw
    have := act_inv_act D w
    rwa [actD w hw] at this
  have hregL : ∀ w : Idx (m + 1) → K, IsW w → w ≠ 0 → ((α⁻¹ : Kˣ) : K) • act h w ≠ w := by
    intro w hw hw0
    have : act h w = act A w := by
      rw [hh, act_mul, actD _ (hLA.W hw)]
    rw [this]
    refine emb0_reg b c _ (Units.ne_zero _) ?_ hw hw0
    simpa using n1
  have hregU : ∀ w : Idx (m + 1) → K, IsW w → w ≠ 0 →
      (((τ * α⁻¹ * τ⁻¹ : Kˣ)) : K) • act (Kk * h⁻¹ * Kk⁻¹) w ≠ w := by
    intro w hw hw0
    have hτ : (τ * α⁻¹ * τ⁻¹ : Kˣ) = α⁻¹ := by rw [mul_comm τ, mul_assoc, mul_inv_cancel, mul_one]
    rw [hτ]
    have h1 : act (Kk * h⁻¹ * Kk⁻¹) w = act (embGL0 m K (y * a⁻¹ * y⁻¹)) w := by
      have hWk : IsW (act Kk⁻¹ w) := hLK.inv.W hw
      have : (Kk * h⁻¹ * Kk⁻¹) = Kk * (A⁻¹ * D⁻¹) * Kk⁻¹ := by rw [hh]; group
      have key : ∀ (P Q R : GL (Idx (m + 1)) K) (v : Idx (m + 1) → K),
          act (P * Q * R) v = act P (act Q (act R v)) := by
        intro P Q R v; rw [act_mul, act_mul]
      rw [this, key Kk (A⁻¹ * D⁻¹) Kk⁻¹ w, act_mul A⁻¹ D⁻¹ (act Kk⁻¹ w), actDinv _ hWk,
        ← act_mul, ← act_mul]
      congr 1
      have c4 : Commute T (Y * A⁻¹ * Y⁻¹) :=
        (cTY.mul_right cTA.inv_right).mul_right cTY.inv_right
      have e2 : Kk * A⁻¹ * Kk⁻¹ = T * (Y * A⁻¹ * Y⁻¹) * T⁻¹ := by rw [hKk]; group
      rw [e2, conj_of_commute c4]
      simp [hA, hY, map_mul, map_inv, mul_assoc]
    rw [h1]
    refine emb0_reg b c _ (Units.ne_zero _) ?_ hw hw0
    simpa using noEig_conj a y α n2
  have hLd' : Lev b c α⁻¹ (Kk * h⁻¹ * Kk⁻¹) := by
    have hτ : (τ * α⁻¹ * τ⁻¹ : Kˣ) = α⁻¹ := by rw [mul_comm τ, mul_assoc, mul_inv_cancel, mul_one]
    rwa [hτ] at hLd
  have c1 := conj_surj_abstract (Rlow m b c) h (Lev_normalizes_Rlow hLh)
    (Lev_centralizer_Rlow hLh hregL)
  have c2 : ∀ y' ∈ Rup m b c, ∃ B ∈ Rup m b c,
      B * (h⁻¹ * embGL0 m K (a * y * a⁻¹ * y⁻¹)) * B⁻¹ =
      (h⁻¹ * embGL0 m K (a * y * a⁻¹ * y⁻¹)) * y' := by
    rw [← hkl]
    have hτ : (τ * α⁻¹ * τ⁻¹ : Kˣ) = α⁻¹ := by rw [mul_comm τ, mul_assoc, mul_inv_cancel, mul_one]
    exact conj_surj_abstract (Rup m b c) (Kk * h⁻¹ * Kk⁻¹) (Lev_normalizes_Rup hLd')
      (Lev_centralizer_Rup hLd' (by rw [hτ] at hregU; exact hregU))
  exact levi_eg (OmegaM (m + 1) K b c) (Rlow m b c) (Rup m b c) (Rlow_le_omega b c β hβ)
    (Rup_le_omega b c β hβ) h _ Kk hhΩ hkΩ (Lev_normalizes_Rlow hLh) hkl c1 c2 _
    (zlow_mem_Rlow b c hw₁) _ (zup_mem_Rup b c hw₂)

end CFSG.LeanEval.Ore.OmegaMinus
