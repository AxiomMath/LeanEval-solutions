module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Omega
public import LeanEval.Ore.Lie.PSU.RankGauss.LeviEG

/-!
# The Levi–Ellers–Gordeev step for Ω⁻
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.LeanEval.Ore.SU3

variable {m : ℕ} {K : Type} [Field K]

theorem mv_mv (g h : GL (Idx m) K) (v : Idx m → K) :
    (g : Matrix (Idx m) (Idx m) K) *ᵥ ((h : Matrix (Idx m) (Idx m) K) *ᵥ v) =
      ((g * h : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, Units.val_mul]

theorem mv_one (v : Idx m → K) : ((1 : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) *ᵥ v = v := by
  simp

theorem noEig_conj (a k : GL (Idx m) K) (α : Kˣ)
    (h : NoEig (a : Matrix (Idx m) (Idx m) K) ((α⁻¹ : Kˣ) : K)) :
    NoEig ((k * a⁻¹ * k⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) (α : K) := by
  intro v hv hc
  set u : Idx m → K := ((k⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) *ᵥ v with hu
  have hu0 : u ≠ 0 := by
    intro h0
    apply hv
    have : v = (k : Matrix (Idx m) (Idx m) K) *ᵥ u := by
      rw [hu, mv_mv, mul_inv_cancel, mv_one]
    rw [this, h0, Matrix.mulVec_zero]
  have e1 : ((a⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) *ᵥ u = (α : K) • u := by
    have h1 := congrArg (fun x => ((k⁻¹ : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) *ᵥ x) hc
    simp only [mv_mv, Matrix.mulVec_smul] at h1
    have h2 : k⁻¹ * (k * a⁻¹ * k⁻¹) = a⁻¹ * k⁻¹ := by group
    rw [h2] at h1
    rw [hu, mv_mv]
    rw [h1]
  have e2 : (a : Matrix (Idx m) (Idx m) K) *ᵥ u = ((α⁻¹ : Kˣ) : K) • u := by
    have h1 := congrArg (fun x => (a : Matrix (Idx m) (Idx m) K) *ᵥ x) e1
    simp only [mv_mv, Matrix.mulVec_smul, mul_inv_cancel, mv_one] at h1
    have h3 : u = (α : K) • ((a : Matrix (Idx m) (Idx m) K) *ᵥ u) := h1
    calc (a : Matrix (Idx m) (Idx m) K) *ᵥ u
        = ((α⁻¹ : Kˣ) : K) • ((α : K) • ((a : Matrix (Idx m) (Idx m) K) *ᵥ u)) := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = ((α⁻¹ : Kˣ) : K) • u := by rw [← h3]
  exact h u hu0 e2

theorem omega_le_iso (m : ℕ) (b c : K) : OmegaM m K b c ≤ Iso m K b c := by
  rw [omega_eq]
  refine Subgroup.commutator_le.2 fun x hx y hy => ?_
  rw [commutatorElement_def]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx hy) (Subgroup.inv_mem _ hx))
    (Subgroup.inv_mem _ hy)

theorem step_comm [Finite K] (b c : K) (β : Kˣ) (hβ : β ≠ 1)
    (a k : GL (Idx m) K) (ha : a ∈ OmegaM m K b c) (hk : k ∈ OmegaM m K b c) (μ : Kˣ)
    (n1 : NoEig (a : Matrix (Idx m) (Idx m) K) ((μ * μ : Kˣ) : K))
    (n2 : NoEig (a : Matrix (Idx m) (Idx m) K) (((μ * μ)⁻¹ : Kˣ) : K))
    {w₁ w₂ : Idx (m + 1) → K} (hw₁ : IsW w₁) (hw₂ : IsW w₂) :
    IsCommIn (OmegaM (m + 1) K b c)
      (zlow b c w₁ hw₁ * embGL0 m K (a * k * a⁻¹ * k⁻¹) * zup b c w₂ hw₂) := by
  haveI : Finite (Matrix (Idx (m + 1)) (Idx (m + 1)) K) :=
    inferInstanceAs (Finite (_ → _ → K))
  set α : Kˣ := μ * μ with hα
  have haI : a ∈ IsoG (Q m K b c) := isoG_of_iso' b c (omega_le_iso m b c ha)
  have hkI : k ∈ IsoG (Q m K b c) := isoG_of_iso' b c (omega_le_iso m b c hk)
  set D := Dt m K α with hD
  set A := embGL0 m K a with hA
  set Kk := embGL0 m K k with hKk
  set h := D * A with hh
  have hLA : Lev b c 1 A := Lev_emb0 b c haI
  have hLK : Lev b c 1 Kk := Lev_emb0 b c hkI
  have hLh : Lev b c α h := by
    have := (Lev_Dt (m := m) b c α).mul hLA
    rwa [mul_one] at this
  have hLd : Lev b c α⁻¹ (Kk * h⁻¹ * Kk⁻¹) := by
    have := (hLK.mul hLh.inv).mul hLK.inv
    simpa using this
  -- the commutator
  have hl : embGL0 m K (a * k * a⁻¹ * k⁻¹) = h * Kk * h⁻¹ * Kk⁻¹ := by
    have c1 : Commute D A := Dt_comm_emb0 α a
    have c2 : Commute D Kk := Dt_comm_emb0 α k
    have c3 : Commute D (A * Kk * A⁻¹) := (c1.mul_right c2).mul_right c1.inv_right
    have e : h * Kk * h⁻¹ * Kk⁻¹ = (D * (A * Kk * A⁻¹) * D⁻¹) * Kk⁻¹ := by
      rw [hh]; group
    have e2 : D * (A * Kk * A⁻¹) * D⁻¹ = A * Kk * A⁻¹ := by
      rw [c3.eq, mul_inv_cancel_right]
    rw [e, e2]
    simp [hA, hKk, map_mul, map_inv, mul_assoc]
  have hkl : Kk * h⁻¹ * Kk⁻¹ = h⁻¹ * embGL0 m K (a * k * a⁻¹ * k⁻¹) := by
    rw [hl]; group
  have hhΩ : h ∈ OmegaM (m + 1) K b c :=
    Subgroup.mul_mem _ (Dt_sq_mem_omega b c μ) (emb0_mem_omega b c ha)
  have hKΩ : Kk ∈ OmegaM (m + 1) K b c := emb0_mem_omega b c hk
  -- action of `h` and of the conjugated inverse on `W`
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
      ((α⁻¹ : Kˣ) : K) • act (Kk * h⁻¹ * Kk⁻¹) w ≠ w := by
    intro w hw hw0
    have h1 : act (Kk * h⁻¹ * Kk⁻¹) w = act (embGL0 m K (k * a⁻¹ * k⁻¹)) w := by
      have hWk : IsW (act Kk⁻¹ w) := hLK.inv.W hw
      have : (Kk * h⁻¹ * Kk⁻¹) = Kk * (A⁻¹ * D⁻¹) * Kk⁻¹ := by rw [hh]; group
      rw [this, act_mul, act_mul, act_mul, actDinv _ hWk]
      simp only [← act_mul]
      congr 1
      simp [hA, hKk, map_mul, map_inv, mul_assoc]
    rw [h1]
    refine emb0_reg b c _ (Units.ne_zero _) ?_ hw hw0
    simpa using noEig_conj a k α n2
  have c1 := conj_surj_abstract (Rlow m b c) h (Lev_normalizes_Rlow hLh)
    (Lev_centralizer_Rlow hLh hregL)
  have c2 : ∀ y ∈ Rup m b c, ∃ B ∈ Rup m b c, B * (h⁻¹ * embGL0 m K (a * k * a⁻¹ * k⁻¹)) * B⁻¹ =
      (h⁻¹ * embGL0 m K (a * k * a⁻¹ * k⁻¹)) * y := by
    rw [← hkl]
    exact conj_surj_abstract (Rup m b c) (Kk * h⁻¹ * Kk⁻¹) (Lev_normalizes_Rup hLd)
      (Lev_centralizer_Rup hLd hregU)
  exact levi_eg (OmegaM (m + 1) K b c) (Rlow m b c) (Rup m b c) (Rlow_le_omega b c β hβ)
    (Rup_le_omega b c β hβ) h _ Kk hhΩ hKΩ (Lev_normalizes_Rlow hLh) hkl c1 c2 _
    (zlow_mem_Rlow b c hw₁) _ (zup_mem_Rup b c hw₂)

end CFSG.LeanEval.Ore.OmegaMinus
