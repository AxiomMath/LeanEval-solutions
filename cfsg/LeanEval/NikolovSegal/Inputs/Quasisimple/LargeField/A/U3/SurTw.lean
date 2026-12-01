module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.Sur

/-!
# `sur_tw`: a twisted variant of `sur_a` (q = 1, the multiplier is a power of `λ σ(λ)`).

Used for `β²` where `β = η σ τ^ε`: on a root coordinate `β²` acts by `μ (λ σ λ)^{±1} σ²`.
The counting argument of `sur_a` needs the fibres of `λ ↦ λ σ(λ)` to be small: they are cosets of
`{ρ | ρ σ(ρ) = 1}`, which has `≤ 2 √|F|` elements.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Finset

section kernel

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Fixed points of a ring automorphism. -/
def fixSet (ψ : F ≃+* F) : Finset F := univ.filter fun x => ψ x = x

theorem fixSet_sq_le (ψ : F ≃+* F) (θ : F) (hθ : ψ θ ≠ θ) :
    (fixSet ψ).card ^ 2 ≤ Fintype.card F := by
  have hinj : Set.InjOn (fun p : F × F => p.1 + p.2 * θ) (↑(fixSet ψ ×ˢ fixSet ψ)) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    simp only [coe_product, Set.mem_prod, mem_coe, fixSet, mem_filter, mem_univ, true_and]
      at hab hab'
    simp only at h
    by_cases hb : b = b'
    · subst hb
      have : a = a' := by simpa using h
      rw [this]
    · exfalso
      apply hθ
      have hne : b - b' ≠ 0 := sub_ne_zero.2 hb
      have hθ' : θ = (a' - a) / (b - b') := by
        field_simp
        linear_combination h
      rw [hθ']
      simp [map_div₀, hab.1, hab'.1, hab.2, hab'.2]
  have := Finset.card_le_card_of_injOn (fun p : F × F => p.1 + p.2 * θ)
    (s := fixSet ψ ×ˢ fixSet ψ) (t := univ) (fun _ _ => mem_univ _) hinj
  simpa [sq, Finset.card_product] using this

/-- `{ρ | ρ ν(ρ) = 1}` -/
def kerN (ν : F ≃+* F) : Finset F := univ.filter fun ρ => ρ * ν ρ = 1

theorem kerN_sq_le (ν : F ≃+* F) : (kerN ν).card ^ 2 ≤ 4 * Fintype.card F := by
  have hF : 0 < Fintype.card F := Fintype.card_pos
  by_cases ha : ∃ θ, ν (ν θ) ≠ θ
  · obtain ⟨θ, hθ⟩ := ha
    have h1 : kerN ν ⊆ fixSet ((ν.trans ν)) := by
      intro ρ hρ
      simp only [kerN, mem_filter, mem_univ, true_and] at hρ
      rw [fixSet, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      show ν (ν ρ) = ρ
      have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hρ
      have : ν ρ = ρ⁻¹ := by field_simp; linear_combination hρ
      rw [this, map_inv₀, this, inv_inv]
    have h2 := fixSet_sq_le (ν.trans ν) θ (by simpa using hθ)
    have h3 := Finset.card_le_card h1
    calc (kerN ν).card ^ 2 ≤ (fixSet (ν.trans ν)).card ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ Fintype.card F := h2
      _ ≤ 4 * Fintype.card F := by omega
  · push Not at ha
    by_cases hb : ∃ θ, ν θ ≠ θ
    · obtain ⟨θ, hθ⟩ := hb
      have hfix := fixSet_sq_le ν θ hθ
      -- map ρ ↦ ρ + ν ρ
      have himg : (kerN ν).image (fun ρ => ρ + ν ρ) ⊆ fixSet ν := by
        intro T hT
        obtain ⟨ρ, _, rfl⟩ := mem_image.1 hT
        rw [fixSet, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        show ν (ρ + ν ρ) = ρ + ν ρ
        rw [map_add, ha ρ, add_comm]
      have hfib : ∀ T ∈ (kerN ν).image (fun ρ => ρ + ν ρ),
          ((kerN ν).filter fun ρ => ρ + ν ρ = T).card ≤ 2 := by
        intro T hT
        obtain ⟨ρ₀, hρ₀, rfl⟩ := mem_image.1 hT
        have hsub : ((kerN ν).filter fun ρ => ρ + ν ρ = ρ₀ + ν ρ₀) ⊆ {ρ₀, ν ρ₀} := by
          intro ρ hρ
          simp only [mem_filter, kerN, mem_univ, true_and] at hρ hρ₀
          have : (ρ - ρ₀) * (ρ - ν ρ₀) = 0 := by
            have e1 := hρ.1
            have e2 := hρ₀
            have e3 := hρ.2
            linear_combination ρ * e3 + e2 - e1
          rcases mul_eq_zero.1 this with h | h
          · simp [sub_eq_zero.1 h]
          · simp [sub_eq_zero.1 h]
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have := Finset.card_le_mul_card_image (kerN ν) 2 hfib
      have h4 := Finset.card_le_card himg
      have h5 : (kerN ν).card ≤ 2 * (fixSet ν).card := this.trans (Nat.mul_le_mul_left 2 h4)
      calc (kerN ν).card ^ 2 ≤ (2 * (fixSet ν).card) ^ 2 := Nat.pow_le_pow_left h5 2
        _ = 4 * (fixSet ν).card ^ 2 := by ring
        _ ≤ 4 * Fintype.card F := Nat.mul_le_mul_left 4 hfix
    · push Not at hb
      have hsub : kerN ν ⊆ {1, -1} := by
        intro ρ hρ
        simp only [kerN, mem_filter, mem_univ, true_and, hb ρ] at hρ
        have : (ρ - 1) * (ρ + 1) = 0 := by linear_combination hρ
        rcases mul_eq_zero.1 this with h | h
        · simp [sub_eq_zero.1 h]
        · simp [eq_neg_of_add_eq_zero_left h]
      have := Finset.card_le_card hsub
      have h2 : ({1, -1} : Finset F).card ≤ 2 := Finset.card_le_two
      have : (kerN ν).card ≤ 2 := this.trans h2
      calc (kerN ν).card ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left this 2
        _ ≤ 4 * Fintype.card F := by omega

theorem fibre_le (ν : F ≃+* F) (s : Bool) (r : F) :
    ((univ.erase (0 : F)).filter fun l => (if s then l * ν l else (l * ν l)⁻¹) = r).card ≤
      (kerN ν).card := by
  classical
  by_cases hne : ((univ.erase (0 : F)).filter fun l => (if s then l * ν l else (l * ν l)⁻¹) =
      r).Nonempty
  · obtain ⟨l₀, hl₀⟩ := hne
    simp only [mem_filter, mem_erase, mem_univ, and_true] at hl₀
    refine Finset.card_le_card_of_injOn (fun l => l / l₀) ?_ ?_
    · intro l hl
      simp only [coe_filter, mem_erase, mem_univ, and_true, Set.mem_setOf_eq] at hl
      simp only [coe_filter, kerN, mem_univ, true_and, Set.mem_setOf_eq]
      have hN : l * ν l = l₀ * ν l₀ := by
        cases s
        · simp only [Bool.false_eq_true, if_false] at hl hl₀
          have := hl.2.trans hl₀.2.symm
          exact inv_injective this
        · simp only [if_true] at hl hl₀
          exact hl.2.trans hl₀.2.symm
      have h0 : l₀ ≠ 0 := hl₀.1
      have h1 : ν l₀ ≠ 0 := by simpa using h0
      rw [map_div₀]
      field_simp
      linear_combination hN
    · intro a _ b _ h
      simp only at h
      have h0 : l₀ ≠ 0 := hl₀.1
      field_simp at h
      exact h
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp

end kernel

section counting

variable {F : Type} [Field F] [DecidableEq F]

theorem exists_lam_fibre (L : Finset F) {M D : ℕ} {ι : Type} (Y : Finset ι)
    (g : ι → Fin M → F → F) (r : ι → Fin M → F)
    (hfib : ∀ y i x, (L.filter fun l => g y i l = x).card ≤ D)
    (hcount : Y.card * D ^ M < L.card ^ M) :
    ∃ lam : Fin M → F, (∀ i, lam i ∈ L) ∧ ∀ y ∈ Y, ∃ i, g y i (lam i) ≠ r y i := by
  classical
  let bad : ι → Finset (Fin M → F) := fun y =>
    Fintype.piFinset fun i => L.filter fun x => g y i x = r y i
  have hbad : ∀ y, (bad y).card ≤ D ^ M := by
    intro y
    rw [Fintype.card_piFinset]
    calc ∏ i, (L.filter fun x => g y i x = r y i).card ≤ ∏ _i : Fin M, D :=
          Finset.prod_le_prod' fun i _ => hfib y i _
      _ = D ^ M := by simp
  have hU : (Y.biUnion bad).card < (Fintype.piFinset fun _ : Fin M => L).card := by
    rw [Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (Y.biUnion bad).card ≤ ∑ y ∈ Y, (bad y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Y, D ^ M := Finset.sum_le_sum fun y _ => hbad y
      _ = Y.card * D ^ M := by simp
      _ < L.card ^ M := hcount
  obtain ⟨lam, hlam, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hU
  refine ⟨lam, fun i => (Fintype.mem_piFinset.1 hlam) i, fun y hy => ?_⟩
  by_contra hcon
  push Not at hcon
  apply hnot
  rw [Finset.mem_biUnion]
  refine ⟨y, hy, ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_filter]
  exact ⟨(Fintype.mem_piFinset.1 hlam) i, hcon i⟩

end counting

theorem num_tw (m : ℕ) (hm : 99 ≤ m) : 256 * (m + 1) ^ 4 < m ^ 6 := by
  have h1 : (m + 1) ^ 4 ≤ (2 * m) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (2 * m) ^ 4 = 16 * m ^ 4 := by ring
  have h3 : 4096 * m ^ 4 < m ^ 6 := by
    have : 4096 < m ^ 2 := by nlinarith
    calc 4096 * m ^ 4 < m ^ 2 * m ^ 4 := by
          have : 0 < m ^ 4 := by positivity
          exact Nat.mul_lt_mul_of_pos_right ‹4096 < m ^ 2› this
      _ = m ^ 6 := by ring
  calc 256 * (m + 1) ^ 4 ≤ 256 * (16 * m ^ 4) := by rw [← h2]; exact Nat.mul_le_mul_left 256 h1
    _ = 4096 * m ^ 4 := by ring
    _ < m ^ 6 := h3

theorem sur_tw : ∃ K₀ L : ℕ, ∀ (F : Type) [Field F] [Finite F], K₀ < Nat.card F →
    ∀ (σ : Fin L → (F ≃+* F)) (μ : Fin L → Bool × Bool → F), (∀ i b, μ i b ≠ 0) →
    ∃ lam : Fin L → F, (∀ i, lam i ≠ 0) ∧ ∀ (b : Bool × Bool) (y : F), ∃ t : Fin L → F,
      y = ∑ i, (μ i b * (if b.1 then lam i * σ i (lam i) else (lam i * σ i (lam i))⁻¹) *
        σ i (σ i (t i)) - t i) := by
  refine ⟨99, 6, ?_⟩
  intro F _ _ hF σ μ hμ
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  rw [hq] at hF
  let L : Finset F := univ.erase 0
  let Y : Finset ((Bool × Bool) × F) := (univ : Finset (Bool × Bool)) ×ˢ (univ.erase (0 : F))
  let N : Fin 6 → F → F := fun i l => l * σ i l
  let g : (Bool × Bool) × F → Fin 6 → F → F := fun y i l =>
    μ i y.1 * (if y.1.1 then N i l else (N i l)⁻¹)
  let r : (Bool × Bool) × F → Fin 6 → F := fun y i => σ i (σ i y.2) / y.2
  let D : ℕ := Nat.sqrt (4 * Fintype.card F)
  have hD : ∀ i, (kerN (σ i)).card ≤ D := by
    intro i
    exact Nat.le_sqrt'.2 (kerN_sq_le (σ i))
  have hfib : ∀ y i x, (L.filter fun l => g y i l = x).card ≤ D := by
    intro y i x
    have hμ0 := hμ i y.1
    have : (L.filter fun l => g y i l = x) =
        ((univ.erase (0 : F)).filter fun l => (if y.1.1 then l * σ i l else (l * σ i l)⁻¹) = x / μ i
            y.1) := by
      apply Finset.filter_congr
      intro l _
      simp only [g, N]
      constructor
      · intro h; field_simp at h ⊢; linear_combination h
      · intro h; field_simp at h ⊢; linear_combination h
    rw [this]
    exact (fibre_le (σ i) y.1.1 _).trans (hD i)
  have hLcard : L.card = Fintype.card F - 1 := by simp [L, Finset.card_erase_of_mem]
  have hYcard : Y.card = 4 * (Fintype.card F - 1) := by
    simp [Y, Finset.card_product, Finset.card_erase_of_mem]
  have hcount : Y.card * D ^ 6 < L.card ^ 6 := by
    rw [hLcard, hYcard]
    have hD2 : D * D ≤ 4 * Fintype.card F := Nat.sqrt_le (4 * Fintype.card F)
    have hq : 100 ≤ Fintype.card F := by omega
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 1 := ⟨Fintype.card F - 1, by omega⟩
    rw [hm] at hD2 ⊢
    simp only [Nat.add_sub_cancel]
    have h1 : D ^ 6 = (D * D) ^ 3 := by ring
    have h2 : (D * D) ^ 3 ≤ (4 * (m + 1)) ^ 3 := Nat.pow_le_pow_left hD2 3
    have h3 := num_tw m (by omega)
    calc 4 * m * D ^ 6 ≤ 4 * m * (4 * (m + 1)) ^ 3 := by rw [h1]; exact Nat.mul_le_mul_left _ h2
      _ = 256 * (m * (m + 1) ^ 3) := by ring
      _ ≤ 256 * ((m + 1) * (m + 1) ^ 3) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ m))
      _ = 256 * (m + 1) ^ 4 := by ring
      _ < m ^ 6 := h3
  obtain ⟨lam, hlamL, hgood⟩ := exists_lam_fibre L Y g r hfib hcount
  have hne : ∀ i, lam i ≠ 0 := fun i => (Finset.mem_erase.1 (hlamL i)).1
  refine ⟨lam, hne, fun b y => ?_⟩
  have key := sum_surj_of_no_fixed (fun i => (σ i).trans (σ i))
    (fun i => μ i b * (if b.1 then N i (lam i) else (N i (lam i))⁻¹)) ?_ y
  · obtain ⟨t, ht⟩ := key
    exact ⟨t, by simpa [N] using ht⟩
  · intro y0 hy0
    obtain ⟨i, hi⟩ := hgood (b, y0) (by simp [Y, hy0])
    refine ⟨i, fun heq => hi ?_⟩
    simp only [RingEquiv.trans_apply] at heq
    show μ i b * (if b.1 then N i (lam i) else (N i (lam i))⁻¹) = σ i (σ i y0) / y0
    exact eq_div_of_mul_eq hy0 heq

end NikolovSegal.Quasisimple.LargeField.A
