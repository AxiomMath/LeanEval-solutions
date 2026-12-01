module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Fam

/-!
# Large-field `AutCover` for `PΩ` (uniform model) (node `om_lf_final`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om CFSG.Open

variable {K : Type} [Field K]

theorem odd_det_ne (h2 : (2 : K) ≠ 0) : (obr_M₀odd K + (obr_M₀odd K)ᵀ).det ≠ 0 := by
  simp only [obr_M₀odd, Matrix.det_unique, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  rwa [one_add_one_eq_two]

theorem plus_det_ne : (obr_M₀plus K + (obr_M₀plus K)ᵀ).det ≠ 0 := by
  simp [obr_M₀plus, Matrix.det_fin_two]

theorem minus_det_ne [Finite K] (b c : K) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    (obr_M₀minus b c + (obr_M₀minus b c)ᵀ).det ≠ 0 := by
  have hdet : (obr_M₀minus b c + (obr_M₀minus b c)ᵀ).det = 4 * c - b ^ 2 := by
    simp [obr_M₀minus, Matrix.det_fin_two]
    ring
  rw [hdet]
  intro h0
  by_cases h2 : (2 : K) = 0
  · have hb : b ^ 2 = 0 := by
      have : (4 : K) = 0 := by
        have : (4 : K) = 2 * 2 := by norm_num
        rw [this, h2]; simp
      rw [this] at h0; simpa using h0
    have hb0 : b = 0 := pow_eq_zero_iff (by norm_num) |>.1 hb
    haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    haveI := Fintype.ofFinite K
    obtain ⟨t, ht⟩ := FiniteField.isSquare_of_char_two (F := K) (ringChar.eq K 2) c
    apply hirr t
    rw [hb0, ht]
    have e : t ^ 2 + 0 * t + t * t = (2 : K) * t ^ 2 := by ring
    rw [e, h2, zero_mul]
  · apply hirr (-b / 2)
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have e : (-b / 2) ^ 2 + b * (-b / 2) + c = (4 * c - b ^ 2) / 4 := by
      field_simp
      ring
    rw [e, h0]; simp

theorem dSL_eq_dMat {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (a₀ : GL (Fin m) K)
    (h : (a₀ : Matrix (Fin m) (Fin m) K).det = 1) :
    dSL m κ K ⟨(a₀ : Matrix (Fin m) (Fin m) K), h⟩ = dMat m κ a₀ := by
  have h1 : Matrix.SpecialLinearGroup.toGL (⟨(a₀ : Matrix (Fin m) (Fin m) K), h⟩ :
      Matrix.SpecialLinearGroup (Fin m) K) = a₀ := Units.ext rfl
  show dL (Matrix.SpecialLinearGroup.toGL _) = _
  rw [h1]
  apply Units.ext; rfl

theorem osmall_of {κ : Type} [Fintype κ] [DecidableEq κ]
    (adm : (K : Type) → [Field K] → Matrix κ κ K → Prop)
    (h : ∀ (K : Type) [Field K] [Finite K] (m : ℕ), 3 ≤ m → ∀ (M₀ : Matrix κ κ K), adm K M₀ →
      ∀ l ∈ Lg m M₀, l ∈ OmG m M₀ → ∃ a₀ : GL (Fin m) K, (a₀ : Matrix (Fin m) (Fin m) K).det = 1 ∧
        ∃ u₁ ∈ Rp m M₀, ∃ u₂ ∈ Rm m M₀, ∃ u₃ ∈ Rp m M₀, ∃ u₄ ∈ Rm m M₀, ∃ u₅ ∈ Rp m M₀,
          l = dMat m κ a₀ * (u₁ * u₂ * u₃ * u₄ * u₅)) : OSmall κ adm := by
  refine ⟨0, fun K _ _ _ m hm M₀ hadm l hl hlΩ => ?_⟩
  obtain ⟨a₀, hdet, u₁, h1, u₂, h2, u₃, h3, u₄, h4, u₅, h5, e⟩ := h K m hm M₀ hadm l hl hlΩ
  exact ⟨⟨_, hdet⟩, u₁, u₃, u₅, u₂, u₄, h1, h3, h5, h2, h4, by rw [dSL_eq_dMat, e]⟩

theorem o_pOmegaOdd_autCover : ∃ K₀ L : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → (2 : K) ≠ 0 →
    AutCover (OmG n (obr_M₀odd K) ⧸ OSc n Unit K (obr_M₀odd K)) L := by
  obtain ⟨K₀, L, h⟩ := om_core Unit ⟨()⟩ (fun K _ M₀ => M₀ = obr_M₀odd K ∧ (2 : K) ≠ 0)
    (fun K _ _ M₀ ⟨e, h2⟩ => e ▸ odd_det_ne h2)
    (osmall_of _ (fun K _ _ m hm M₀ ⟨e, h2⟩ l hl hlΩ => by
      subst e
      have e1 : obr_M₀odd K = (1 : Matrix Unit Unit K) := by ext i j; simp [obr_M₀odd]
      rw [e1] at hl hlΩ
      rw [e1]
      exact oslv_odd h2 hm hl hlΩ))
  exact ⟨K₀, L, fun n hn K _ _ hK h2 =>
    o_autCover_odd n hn h2 (h K hK n hn (obr_M₀odd K) ⟨rfl, h2⟩)⟩

theorem o_pOmegaPlus_autCover : ∃ K₀ L : ℕ, ∀ (m : ℕ), 4 ≤ m → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K →
    AutCover (OmG m (obr_M₀plus K) ⧸ OSc m (Fin 2) K (obr_M₀plus K)) L := by
  obtain ⟨K₀, L, h⟩ := om_core (Fin 2) ⟨0⟩ (fun K _ M₀ => M₀ = obr_M₀plus K)
    (fun K _ _ M₀ e => e ▸ plus_det_ne)
    (osmall_of _ (fun K _ _ m hm M₀ e l hl hlΩ => by
      subst e
      exact oslv_plus hm hl hlΩ))
  exact ⟨K₀, L, fun m hm K _ _ hK =>
    o_autCover_plus m hm (h K hK m (by omega) (obr_M₀plus K) rfl)⟩

theorem o_pOmegaMinus_autCover : ∃ K₀ L : ℕ, ∀ (n : ℕ), 4 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (b c : K), (∀ s : K, s ^ 2 + b * s + c ≠ 0) →
    AutCover (OmG (n - 1) (obr_M₀minus b c) ⧸ OSc (n - 1) (Fin 2) K (obr_M₀minus b c)) L := by
  obtain ⟨K₀, L, h⟩ := om_core (Fin 2) ⟨0⟩
    (fun K _ M₀ => ∃ b c : K, (∀ s : K, s ^ 2 + b * s + c ≠ 0) ∧ M₀ = obr_M₀minus b c)
    (fun K _ _ M₀ ⟨b, c, hirr, e⟩ => e ▸ minus_det_ne b c hirr)
    (osmall_of _ (fun K _ _ m hm M₀ ⟨b, c, hirr, e⟩ l hl hlΩ => by
      subst e
      exact oslv_minus hirr hm hl hlΩ))
  exact ⟨K₀, L, fun n hn K _ _ hK b c hirr =>
    o_autCover_minus n (by omega) hn b c hirr
      (h K hK (n - 1) (by omega) (obr_M₀minus b c) ⟨b, c, hirr, rfl⟩)⟩

end NikolovSegal.Quasisimple.LargeField.O
