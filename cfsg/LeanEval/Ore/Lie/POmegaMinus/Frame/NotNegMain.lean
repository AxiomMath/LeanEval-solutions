module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.NotNegD
public import LeanEval.Ore.Lie.POmegaMinus.Frame.NotNegW
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Pivot

/-!
# `exists_pivot_not_neg`: assembly
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem pivot_coord (b c : K) (x : Idx (m + 1) → K) : Bf b c x (F0 m) = x (.inl 0) := Bf_F0_right b c x

/-- type S with `a ≠ 0`: Step A gives a pivot-1 conjugate that is not of type S. -/
theorem notS_ne [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (hm : 1 ≤ m)
    {g : GL (Idx (m + 1)) K} (hI : g ∈ IsoG (Q (m + 1) K b c))
    (hp : act g (E0 m) (.inl 0) = 1) (hS : TypeS b c g) (ha : strip (act g (E0 m)) ≠ 0) :
    ∃ r ∈ IsoG (Q (m + 1) K b c), act (r * g * r⁻¹) (E0 m) (.inl 0) = 1 ∧
      ¬ TypeS b c (r * g * r⁻¹) := by
  obtain ⟨w, hw, hwa, hind⟩ := exists_stepA_w b c hbc hm _ (IsW.strip _) ha
  refine ⟨eichGL b c (E0 m) w (Q_E0 b c) (Bf_E0_W b c hw), eichGL_mem_iso b c _ _ _ _, ?_⟩
  exact stepA b c hbc hI hp hS hw (fun x => act_eichGL b c _ _ _ _ x)
    (fun x => act_eichGL_inv b c _ _ _ _ x) hwa hind

/-- type S with `a = 0`: Step B gives a pivot-1 conjugate with `a ≠ 0`. -/
theorem stepB_ex [Finite K] (b c : K) (h2 : (2 : K) ≠ 0) (hm : 1 ≤ m)
    {g : GL (Idx (m + 1)) K} (hI : g ∈ IsoG (Q (m + 1) K b c))
    (hp : act g (E0 m) (.inl 0) = 1) (hS : TypeS b c g) (ha0 : strip (act g (E0 m)) = 0) :
    ∃ r ∈ IsoG (Q (m + 1) K b c), act (r * g * r⁻¹) (E0 m) (.inl 0) = 1 ∧
      strip (act (r * g * r⁻¹) (E0 m)) ≠ 0 := by
  obtain ⟨w, hw, hw0, hQw, hperp⟩ := exists_sing_perp b c hm (strip (act g (F0 m)))
  set r := eichGL b c (F0 m) w (Q_F0 b c) (Bf_F0_W b c hw) with hr
  refine ⟨r, eichGL_mem_iso b c _ _ _ _, ?_⟩
  have hE := stepB b c (r := r) hI hp hS ha0 hw hQw (hperp := hperp)
    (fun x => by rw [hr]; exact act_eichGL b c _ _ _ _ x)
    (fun x => by rw [hr]; exact act_eichGL_inv b c _ _ _ _ x)
  rw [hE]
  refine ⟨?_, ?_⟩
  · simp [hw.1, E0_e]
  · rw [strip_add, strip_smul, strip_E0, strip_of_isW hw]
    simp only [zero_add]
    intro h
    rcases smul_eq_zero.1 h with h | h
    · exact h2 h
    · exact hw0 h

/-- a pivot-1 conjugate that is not of type S. -/
theorem exists_notS [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0)
    (hK : 3 ≤ Nat.card K) (h2 : (2 : K) ≠ 0) (hm : 1 ≤ m) (g : GL (Idx (m + 1)) K)
    (hgI : g ∈ IsoG (Q (m + 1) K b c)) (hgZ : g ∉ StatedScalars (Idx (m + 1)) K) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), act (k * g * k⁻¹) (E0 m) (.inl 0) = 1 ∧
      ¬ TypeS b c (k * g * k⁻¹) := by
  obtain ⟨k1, hk1, hp1⟩ := pivot_exists b c hbc hK hm g hgI hgZ
  rw [pivot_coord] at hp1
  set g1 := k1 * g * k1⁻¹ with hg1
  have hg1I : g1 ∈ IsoG (Q (m + 1) K b c) :=
    (IsoG _).mul_mem ((IsoG _).mul_mem hk1 hgI) ((IsoG _).inv_mem hk1)
  by_cases hS : TypeS b c g1
  swap
  · exact ⟨k1, hk1, hp1, hS⟩
  by_cases ha : strip (act g1 (E0 m)) = 0
  · obtain ⟨r, hr, hrp, hra⟩ := stepB_ex b c h2 hm hg1I hp1 hS ha
    have hg2I : r * g1 * r⁻¹ ∈ IsoG (Q (m + 1) K b c) :=
      (IsoG _).mul_mem ((IsoG _).mul_mem hr hg1I) ((IsoG _).inv_mem hr)
    by_cases hS2 : TypeS b c (r * g1 * r⁻¹)
    · obtain ⟨r2, hr2, hrp2, hS3⟩ := notS_ne b c hbc hm hg2I hrp hS2 hra
      refine ⟨r2 * r * k1, (IsoG _).mul_mem ((IsoG _).mul_mem hr2 hr) hk1, ?_⟩
      have e : r2 * r * k1 * g * (r2 * r * k1)⁻¹ = r2 * (r * g1 * r⁻¹) * r2⁻¹ := by
        rw [hg1]; group
      rw [e]; exact ⟨hrp2, hS3⟩
    · refine ⟨r * k1, (IsoG _).mul_mem hr hk1, ?_⟩
      have e : r * k1 * g * (r * k1)⁻¹ = r * g1 * r⁻¹ := by rw [hg1]; group
      rw [e]; exact ⟨hrp, hS2⟩
  · obtain ⟨r, hr, hrp, hS2⟩ := notS_ne b c hbc hm hg1I hp1 hS ha
    refine ⟨r * k1, (IsoG _).mul_mem hr hk1, ?_⟩
    have e : r * k1 * g * (r * k1)⁻¹ = r * g1 * r⁻¹ := by rw [hg1]; group
    rw [e]; exact ⟨hrp, hS2⟩

theorem exists_pivot_not_neg_proof [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0)
    (hK : 3 ≤ Nat.card K) {m : ℕ} (hm : 1 ≤ m) (g : GL (Idx (m + 1)) K)
    (hgI : g ∈ IsoG (Q (m + 1) K b c)) (hgZ : g ∉ StatedScalars (Idx (m + 1)) K) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), Bf b c (act (k * g * k⁻¹) (E0 m)) (F0 m) = 1 ∧
      ((2 : K) ≠ 0 → ∀ (w₁ w₂ : Idx (m + 1) → K) (h₁ : w₁ (.inl 0) = 0 ∧ w₁ (.inr (.inl 0)) = 0)
        (h₂ : w₂ (.inl 0) = 0 ∧ w₂ (.inr (.inl 0)) = 0) (G : GL (Idx m) K),
        k * g * k⁻¹ = zlow b c w₁ h₁ * embGL0 m K G * zup b c w₂ h₂ → G ≠ -1) := by
  by_cases h2 : (2 : K) = 0
  · obtain ⟨k1, hk1, hp1⟩ := pivot_exists b c hbc hK hm g hgI hgZ
    exact ⟨k1, hk1, hp1, fun h => absurd h2 h⟩
  · obtain ⟨k, hk, hp, hS⟩ := exists_notS b c hbc hK h2 hm g hgI hgZ
    refine ⟨k, hk, by rw [pivot_coord]; exact hp, fun _ w₁ w₂ h₁ h₂ G hdec hG => hS ?_⟩
    subst hG
    exact typeS_of_decomp b c h₁ h₂ hdec

end CFSG.LeanEval.Ore.OmegaMinus
