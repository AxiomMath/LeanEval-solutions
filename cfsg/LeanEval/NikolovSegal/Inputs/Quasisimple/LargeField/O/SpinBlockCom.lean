module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.SpinBlock
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.VblockAux

/-!
# Commuting blocks in the same slots (node `om_lf_spinblockcom`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open NikolovSegal.Quasisimple.LargeField.A

open scoped Pointwise

variable {G : Type*} [Group G]

theorem prodFin_mul_comm {M : ℕ} (A B : Fin M → G) (hAB : ∀ k l, Commute (B k) (A l)) :
    prodFin (fun k => A k * B k) = prodFin A * prodFin B := by
  induction M with
  | zero => simp [prodFin_zero']
  | succ M ih =>
    rw [prodFin_succ', prodFin_succ' A, prodFin_succ' B,
      ih (fun k => A k.succ) (fun k => B k.succ) (fun k l => hAB _ _)]
    have h1 : Commute (B 0) (prodFin fun k : Fin M => A k.succ) := by
      unfold prodFin
      apply Commute.list_prod_right
      intro a ha
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
      exact hAB _ _
    calc A 0 * B 0 * ((prodFin fun k : Fin M => A k.succ) * prodFin fun k : Fin M => B k.succ)
        = A 0 * (B 0 * (prodFin fun k : Fin M => A k.succ)) * prodFin fun k : Fin M => B k.succ :=
            by
          simp only [mul_assoc]
      _ = _ := by rw [h1.eq]; simp only [mul_assoc]

/-- Two commuting stable blocks covered in the same slots. -/
theorem coverSet_two_blocks {M : ℕ} (φ : Fin M → MulAut G) (B₁ B₂ : Subgroup G)
    (hc : ∀ x ∈ B₁, ∀ y ∈ B₂, Commute x y)
    (hst₁ : ∀ i x, x ∈ B₁ → φ i x ∈ B₁) (hst₂ : ∀ i x, x ∈ B₂ → φ i x ∈ B₂)
    (S₁ S₂ : Set G) (a₁ a₂ : Fin M → G) (ha₁ : ∀ i, a₁ i ∈ B₁) (ha₂ : ∀ i, a₂ i ∈ B₂)
    (h₁ : CoverSet S₁ (B₁ : Set G) (fun i => φ i * MulAut.conj (a₁ i)))
    (h₂ : CoverSet S₂ (B₂ : Set G) (fun i => φ i * MulAut.conj (a₂ i))) :
    CoverSet (S₁ * S₂) ((B₁ ⊔ B₂ : Subgroup G) : Set G)
      (fun i => φ i * MulAut.conj (a₁ i * a₂ i)) := by
  rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
  obtain ⟨x₁, hx₁, e₁⟩ := h₁ s₁ hs₁
  obtain ⟨x₂, hx₂, e₂⟩ := h₂ s₂ hs₂
  refine ⟨fun i => x₁ i * x₂ i, fun i => Subgroup.mul_mem_sup (hx₁ i) (hx₂ i), ?_⟩
  have key : ∀ i, twComm (φ i * MulAut.conj (a₁ i * a₂ i)) (x₁ i * x₂ i) =
      twComm (φ i * MulAut.conj (a₁ i)) (x₁ i) * twComm (φ i * MulAut.conj (a₂ i)) (x₂ i) := by
    intro i
    have c1 : Commute (a₁ i) (x₂ i) := hc _ (ha₁ i) _ (hx₂ i)
    have c2 : Commute (a₂ i) (x₁ i) := (hc _ (hx₁ i) _ (ha₂ i)).symm
    have hconj : ∀ {a x : G}, Commute a x → a * x * a⁻¹ = x := fun h => by
      rw [h.eq, mul_inv_cancel_right]
    have hsplit : (a₁ i * a₂ i) * (x₁ i * x₂ i) * (a₁ i * a₂ i)⁻¹ =
        (a₁ i * x₁ i * (a₁ i)⁻¹) * (a₂ i * x₂ i * (a₂ i)⁻¹) := by
      have e1 : (a₁ i * a₂ i) * (x₁ i * x₂ i) * (a₁ i * a₂ i)⁻¹ =
          a₁ i * ((a₂ i * x₁ i * (a₂ i)⁻¹) * (a₂ i * x₂ i * (a₂ i)⁻¹)) * (a₁ i)⁻¹ := by group
      rw [e1, hconj c2]
      have e2 : a₁ i * (x₁ i * (a₂ i * x₂ i * (a₂ i)⁻¹)) * (a₁ i)⁻¹ =
          (a₁ i * x₁ i * (a₁ i)⁻¹) * (a₁ i * (a₂ i * x₂ i * (a₂ i)⁻¹) * (a₁ i)⁻¹) := by group
      rw [e2]
      congr 1
      have hc' : Commute (a₁ i) (a₂ i * x₂ i * (a₂ i)⁻¹) :=
        (hc _ (ha₁ i) _ (B₂.mul_mem (B₂.mul_mem (ha₂ i) (hx₂ i)) (B₂.inv_mem (ha₂ i))))
      exact hconj hc'
    have u1 : a₁ i * x₁ i * (a₁ i)⁻¹ ∈ B₁ :=
        B₁.mul_mem (B₁.mul_mem (ha₁ i) (hx₁ i)) (B₁.inv_mem (ha₁ i))
    have u2 : a₂ i * x₂ i * (a₂ i)⁻¹ ∈ B₂ :=
        B₂.mul_mem (B₂.mul_mem (ha₂ i) (hx₂ i)) (B₂.inv_mem (ha₂ i))
    have t1 : (x₁ i)⁻¹ * φ i (a₁ i * x₁ i * (a₁ i)⁻¹) ∈ B₁ :=
      B₁.mul_mem (B₁.inv_mem (hx₁ i)) (hst₁ i _ u1)
    have hcx : Commute (x₂ i)⁻¹ ((x₁ i)⁻¹ * φ i (a₁ i * x₁ i * (a₁ i)⁻¹)) :=
      (hc _ t1 _ (B₂.inv_mem (hx₂ i))).symm
    have hL : (φ i * MulAut.conj (a₁ i * a₂ i)) (x₁ i * x₂ i) =
        φ i (a₁ i * x₁ i * (a₁ i)⁻¹) * φ i (a₂ i * x₂ i * (a₂ i)⁻¹) := by
      rw [MulAut.mul_apply, MulAut.conj_apply, hsplit, map_mul]
    have hL1 : (φ i * MulAut.conj (a₁ i)) (x₁ i) = φ i (a₁ i * x₁ i * (a₁ i)⁻¹) := by
      rw [MulAut.mul_apply, MulAut.conj_apply]
    have hL2 : (φ i * MulAut.conj (a₂ i)) (x₂ i) = φ i (a₂ i * x₂ i * (a₂ i)⁻¹) := by
      rw [MulAut.mul_apply, MulAut.conj_apply]
    show (x₁ i * x₂ i)⁻¹ * (φ i * MulAut.conj (a₁ i * a₂ i)) (x₁ i * x₂ i) =
      ((x₁ i)⁻¹ * (φ i * MulAut.conj (a₁ i)) (x₁ i)) *
        ((x₂ i)⁻¹ * (φ i * MulAut.conj (a₂ i)) (x₂ i))
    rw [hL, hL1, hL2]
    calc (x₁ i * x₂ i)⁻¹ * (φ i (a₁ i * x₁ i * (a₁ i)⁻¹) * φ i (a₂ i * x₂ i * (a₂ i)⁻¹))
        = ((x₂ i)⁻¹ * ((x₁ i)⁻¹ * φ i (a₁ i * x₁ i * (a₁ i)⁻¹))) * φ i (a₂ i * x₂ i * (a₂ i)⁻¹) :=
            by
          simp only [mul_inv_rev, mul_assoc]
      _ = ((x₁ i)⁻¹ * φ i (a₁ i * x₁ i * (a₁ i)⁻¹)) * ((x₂ i)⁻¹ * φ i (a₂ i * x₂ i * (a₂ i)⁻¹)) :=
          by
          rw [hcx.eq]; simp only [mul_assoc]
  have hT2 : ∀ i, twComm (φ i * MulAut.conj (a₂ i)) (x₂ i) ∈ B₂ := fun i => by
    simp only [twComm, MulAut.mul_apply, MulAut.conj_apply]
    exact B₂.mul_mem (B₂.inv_mem (hx₂ i)) (hst₂ i _ (B₂.mul_mem (B₂.mul_mem (ha₂ i) (hx₂ i))
      (B₂.inv_mem (ha₂ i))))
  have hT1 : ∀ i, twComm (φ i * MulAut.conj (a₁ i)) (x₁ i) ∈ B₁ := fun i => by
    simp only [twComm, MulAut.mul_apply, MulAut.conj_apply]
    exact B₁.mul_mem (B₁.inv_mem (hx₁ i)) (hst₁ i _ (B₁.mul_mem (B₁.mul_mem (ha₁ i) (hx₁ i))
      (B₁.inv_mem (ha₁ i))))
  have hfun : (fun i => twComm (φ i * MulAut.conj (a₁ i * a₂ i)) (x₁ i * x₂ i)) =
      fun i => twComm (φ i * MulAut.conj (a₁ i)) (x₁ i) *
        twComm (φ i * MulAut.conj (a₂ i)) (x₂ i) := funext key
  have hfun' : (fun i => twComm ((fun i => φ i * MulAut.conj (a₁ i * a₂ i)) i) (x₁ i * x₂ i)) =
      fun i => twComm (φ i * MulAut.conj (a₁ i)) (x₁ i) *
        twComm (φ i * MulAut.conj (a₂ i)) (x₂ i) := hfun
  rw [hfun', prodFin_mul_comm _ _ (fun k l => (hc _ (hT1 l) _ (hT2 k)).symm), ← e₁, ← e₂]

theorem prodFin_castSucc {r : ℕ} (s : Fin (r + 1) → G) :
    prodFin s = prodFin (fun l : Fin r => s l.castSucc) * s (Fin.last r) := by
  unfold prodFin
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

theorem iSup_fin_succ {r : ℕ} (B : Fin (r + 1) → Subgroup G) :
    (⨆ l, B l) = (⨆ l : Fin r, B l.castSucc) ⊔ B (Fin.last r) := by
  apply le_antisymm
  · refine iSup_le fun l => ?_
    refine Fin.lastCases ?_ (fun l => ?_) l
    · exact le_sup_right
    · exact le_sup_of_le_left (le_iSup (fun l : Fin r => B l.castSucc) l)
  · refine sup_le (iSup_le fun l => le_iSup B l.castSucc) (le_iSup B _)

/-- Many commuting stable blocks covered in the same slots. -/
theorem coverSet_blocks {M : ℕ} (φ : Fin M → MulAut G) :
    ∀ {r : ℕ} (B : Fin r → Subgroup G) (S : Fin r → Set G)
    (hc : ∀ k l, k ≠ l → ∀ x ∈ B k, ∀ y ∈ B l, Commute x y)
    (hst : ∀ i l x, x ∈ B l → φ i x ∈ B l)
    (hcov : ∀ l, ∃ a : Fin M → G, (∀ i, a i ∈ B l) ∧
      CoverSet (S l) (B l : Set G) (fun i => φ i * MulAut.conj (a i))),
    ∃ a : Fin M → G, (∀ i, a i ∈ ⨆ l, B l) ∧
      CoverSet {z | ∃ s : Fin r → G, (∀ l, s l ∈ S l) ∧ z = prodFin s} ((⨆ l,
          B l : Subgroup G) : Set G)
        (fun i => φ i * MulAut.conj (a i)) := by
  intro r
  induction r with
  | zero =>
    intro B S _ _ _
    refine ⟨fun _ => 1, fun i => one_mem _, ?_⟩
    rintro z ⟨s, -, rfl⟩
    exact ⟨fun _ => 1, fun i => one_mem _, by simp [prodFin, twComm]⟩
  | succ r ih =>
    intro B S hc hst hcov
    obtain ⟨a₀, ha₀, h₀⟩ := ih (fun l => B l.castSucc) (fun l => S l.castSucc)
      (fun k l hkl x hx y hy => hc _ _ (fun h => hkl (Fin.castSucc_injective _ h)) x hx y hy)
      (fun i l x hx => hst i _ x hx) (fun l => hcov l.castSucc)
    obtain ⟨a₁, ha₁, h₁⟩ := hcov (Fin.last r)
    have hcom : ∀ x ∈ (⨆ l : Fin r, B l.castSucc), ∀ y ∈ B (Fin.last r), Commute x y := by
      intro x hx y hy
      induction hx using Subgroup.iSup_induction' with
      | hp l x hx => exact hc _ _ (Fin.castSucc_lt_last l).ne x hx y hy
      | h1 => exact Commute.one_left _
      | hmul x x' _ _ h1 h2 => exact h1.mul_left h2
    have hstP : ∀ i x, x ∈ (⨆ l : Fin r, B l.castSucc) → φ i x ∈ (⨆ l : Fin r, B l.castSucc) := by
      intro i x hx
      induction hx using Subgroup.iSup_induction' with
      | hp l x hx => exact Subgroup.mem_iSup_of_mem l (hst i _ x hx)
      | h1 => simp
      | hmul x x' _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2
    have h2 := coverSet_two_blocks φ (⨆ l : Fin r, B l.castSucc) (B (Fin.last r)) hcom hstP
      (fun i x hx => hst i _ x hx) _ _ a₀ a₁ ha₀ ha₁ h₀ h₁
    refine ⟨fun i => a₀ i * a₁ i, fun i => ?_, ?_⟩
    · rw [iSup_fin_succ]; exact Subgroup.mul_mem_sup (ha₀ i) (ha₁ i)
    · rw [iSup_fin_succ]
      intro z hz
      obtain ⟨s, hs, rfl⟩ := hz
      rw [prodFin_castSucc]
      exact h2 _ ⟨_, ⟨fun l => s l.castSucc, fun l => hs _, rfl⟩, s (Fin.last r), hs _, rfl⟩

end NikolovSegal.Quasisimple.LargeField.O
