module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.Induction
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Induction

/-!
# `frame_exists` by induction on `m`, from the base case, pivot avoidance and the Levi/spinor lemma
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {K : Type} [Field K]

theorem scalar_cases (b c : K) {m : ℕ} (hm : 1 ≤ m) {G : GL (Idx m) K}
    (hG : G ∈ IsoG (Q m K b c)) (hs : G ∈ StatedScalars (Idx m) K) : G = 1 ∨ G = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨u, hu⟩ := hs
  have hact : ∀ v : Idx (m + 1) → K, act G v = (u : K) • v := by
    intro v
    have hmat : (G : Matrix (Idx (m + 1)) (Idx (m + 1)) K) = (u : K) • 1 := by
      rw [← hu]
      ext i j
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply, Matrix.diagonal_apply]
    unfold act
    rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 := Q_act_of_mem b c hG (E0 m + F0 m)
  rw [hact, Q_smul, Q_add, Q_E0, Q_F0, Bf_E0_F0] at h1
  have hu2 : (u : K) * u = 1 := by linear_combination h1
  rcases mul_self_eq_one_iff.1 hu2 with h | h
  · left
    have : u = 1 := Units.ext h
    rw [← hu, this, map_one]
  · right
    have : u = -1 := Units.ext (by simpa using h)
    rw [← hu, this]
    ext i j
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.one_apply]

theorem frame_ind_gen [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0)
    (hP : ∀ m : ℕ, 1 ≤ m → ∀ g : GL (Idx (m + 1)) K, g ∈ IsoG (Q (m + 1) K b c) →
      g ∉ StatedScalars (Idx (m + 1)) K →
      ∃ k ∈ IsoG (Q (m + 1) K b c), Bf b c (act (k * g * k⁻¹) (E0 m)) (F0 m) = 1 ∧
        ((2 : K) ≠ 0 → ∀ (w₁ w₂ : Idx (m + 1) → K)
          (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0)
          (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0) (G : GL (Idx m) K),
          k * g * k⁻¹ = zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂ → G ≠ -1))
    (hE : ∀ m : ℕ, 1 ≤ m → ∀ (w : Idx (m + 1) → K) (h : w (.inl 0) = 0 ∧ w (.inr (.inl 0)) = 0),
      zlow b c w h ∈ OmegaM (m + 1) K b c ∧ zup b c w h ∈ OmegaM (m + 1) K b c)
    (hS : ∀ (m : ℕ), 1 ≤ m → ∀ M : GL (Idx m) K, M ∈ Iso m K b c →
      embGL0 m K M ∈ OmegaM (m + 1) K b c → M ∈ OmegaM m K b c) :
    ∀ m : ℕ, 1 ≤ m → ∀ g : GL (Idx m) K, g ∈ OmegaM m K b c → g ∉ StatedScalars (Idx m) K →
      ∃ k ∈ IsoG (Q m K b c), FrameCond b c g k ∧ FramePGood g k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro g hg hgZ
    obtain ⟨k, hk, w₁, w₂, h₁, h₂, hdec⟩ := frame_base_one b c hbc g hg hgZ
    have : k * g * k⁻¹ = zlow b c w₁ h₁ * embGL0 0 K 1 * zup b c w₂ h₂ := by
      rw [map_one, mul_one]; exact hdec
    exact frameGood_step b c hk w₁ w₂ h₁ h₂ this (frameDet_one b c)
  | succ m hm ih =>
    intro g hg hgZ
    have hgI : g ∈ IsoG (Q (m + 1) K b c) := isoG_of_iso' b c (omega_le_iso _ b c hg)
    obtain ⟨k, hk, hpiv, hneg⟩ := hP m hm g hgI hgZ
    have hkI : k ∈ Iso (m + 1) K b c := iso_of_isoG' b c hk
    have hg' : k * g * k⁻¹ ∈ OmegaM (m + 1) K b c := conj_mem_omega _ K b c hkI hg
    have hg'I : k * g * k⁻¹ ∈ IsoG (Q (m + 1) K b c) := isoG_of_iso' b c (omega_le_iso _ b c hg')
    obtain ⟨w₁, w₂, h₁, h₂, G, hG, hdec⟩ := levi_step b c hg'I hpiv
    have hGI : G ∈ Iso m K b c := iso_of_isoG' b c hG
    have hlow : zlow b c w₁ h₁ ∈ OmegaM (m + 1) K b c := (hE m hm w₁ h₁).1
    have hup : zup b c w₂ h₂ ∈ OmegaM (m + 1) K b c := (hE m hm w₂ h₂).2
    have hemb : embGL0 m K G ∈ OmegaM (m + 1) K b c := by
      have e : embGL0 m K G = (zlow b c w₁ h₁)⁻¹ * (k * g * k⁻¹) * (zup b c w₂ h₂)⁻¹ := by
        rw [hdec]; group
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hlow) hg')
        (Subgroup.inv_mem _ hup)
    have hGΩ : G ∈ OmegaM m K b c := hS m hm G hGI hemb
    by_cases hsc : G ∈ StatedScalars (Idx m) K
    · have hG1 : G = 1 := by
        rcases scalar_cases b c (by omega) hG hsc with h | h
        · exact h
        · by_cases h2 : (2 : K) = 0
          · have : (-1 : GL (Idx m) K) = 1 := by
              have h1 : (-1 : K) = 1 := by linear_combination (-1 : K) * h2
              apply Units.ext
              ext i j
              simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply]
              split_ifs <;> simp [h1]
            rw [h, this]
          · exact absurd h (hneg h2 w₁ w₂ h₁ h₂ G hdec)
      subst hG1
      exact frameGood_step b c hk w₁ w₂ h₁ h₂ hdec (frameDet_one b c)
    · obtain ⟨k', hk', hF, hP⟩ := ih G hGΩ hsc
      exact frameGood_step b c hk w₁ w₂ h₁ h₂ hdec ⟨k', hk', hF, hP.1⟩

theorem frame_ind [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0) (hK : 3 ≤ Nat.card K)
    (hS : ∀ (m : ℕ), 1 ≤ m → ∀ M : GL (Idx m) K, M ∈ Iso m K b c →
      embGL0 m K M ∈ OmegaM (m + 1) K b c → M ∈ OmegaM m K b c) :
    ∀ m : ℕ, 1 ≤ m → ∀ g : GL (Idx m) K, g ∈ OmegaM m K b c → g ∉ StatedScalars (Idx m) K →
      ∃ k ∈ IsoG (Q m K b c), FrameCond b c g k ∧ FramePGood g k := by
  obtain ⟨β, hβ⟩ := exists_ne_one_unit hK
  exact frame_ind_gen b c hbc (fun m hm g hgI hgZ => exists_pivot_not_neg b c hbc hK hm g hgI hgZ)
    (fun m hm w h => ⟨zlow_mem_omega b c β hβ h, zup_mem_omega b c β hβ h⟩) hS

end CFSG.LeanEval.Ore.OmegaMinus
