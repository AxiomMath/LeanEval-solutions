module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.EichTwo2

/-!
# Over `𝔽₂`: every `E(e,w)`, `w ∈ W`, lies in `Ω` (nonsingular vectors generate `W` additively)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem shp_add (i : Fin (m + 1)) (p q u v p' q' u' v' : K) :
    shp i p q u v + shp i p' q' u' v' = shp i (p + p') (q + q') (u + u') (v + v') := by
  unfold shp
  simp only [Pi.single_add]
  abel

theorem eich_all_mem_omega [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hc2 : Nat.card K = 2) (e : Idx (m + 1) → K) (he : Q (m + 1) K b c e = 0)
    (hW : ∀ w, IsW w → Bf b c e w = 0) {w : Idx (m + 1) → K} (hw : IsW w) :
    eichGL b c e w he (hW w hw) ∈ OmegaM (m + 1) K b c := by
  have h2 := char_two_of_card_two hc2
  have hc1 : c = 1 := by
    have : c ≠ 0 := by simpa using hbc 0
    exact (eq_zero_or_one_of_card_two hc2 c).resolve_left this
  set P : (Idx (m + 1) → K) → Prop := fun x =>
    ∃ hx : IsW x, eichGL b c e x he (hW x hx) ∈ OmegaM (m + 1) K b c with hP
  have P0 : P 0 := ⟨IsW.zero, by
    rw [eichGL_zero b c e he]; exact Subgroup.one_mem _⟩
  have Padd : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨hx, hxm⟩ ⟨hy, hym⟩
    refine ⟨hx.add hy, ?_⟩
    have := eichGL_mul b c e x y he (hW x hx) (hW y hy) (hW (x + y) (hx.add hy))
    rw [← this]
    exact Subgroup.mul_mem _ hxm hym
  have Pq : ∀ x (hx : IsW x), Q (m + 1) K b c x = 1 → P x := fun x hx hq =>
    ⟨hx, eich_nonsing_mem_omega b c hbc hc2 e he hW hx hq⟩
  have Pa0 : P (Pi.single (.inr (.inr 0)) 1) := by
    have hs : (Pi.single (.inr (.inr 0)) 1 : Idx (m + 1) → K) = shp 0 0 0 1 0 := by
      simp [shp]
    refine Pq _ ⟨by simp, by simp⟩ ?_
    rw [hs, Q_shp]; simp
  have Pa1 : P (Pi.single (.inr (.inr 1)) 1) := by
    have hs : (Pi.single (.inr (.inr 1)) 1 : Idx (m + 1) → K) = shp 0 0 0 0 1 := by
      simp [shp]
    refine Pq _ ⟨by simp, by simp⟩ ?_
    rw [hs, Q_shp]; simp [hc1]
  have Pe : ∀ i : Fin (m + 1), i ≠ 0 → P (Pi.single (.inl i) 1) := by
    intro i hi
    have e1 : (Pi.single (.inl i) 1 : Idx (m + 1) → K) = shp i 1 0 1 0 + shp i 0 0 1 0 := by
      rw [shp_add]; simp [shp, h2, one_add_one_eq_two]
    rw [e1]
    refine Padd _ _ (Pq _ (shp_isW hi _ _ _ _) ?_) (Pq _ (shp_isW hi _ _ _ _) ?_) <;>
      (rw [Q_shp]; simp)
  have Pf : ∀ i : Fin (m + 1), i ≠ 0 → P (Pi.single (.inr (.inl i)) 1) := by
    intro i hi
    have e1 : (Pi.single (.inr (.inl i)) 1 : Idx (m + 1) → K) = shp i 0 1 1 0 + shp i 0 0 1 0 := by
      rw [shp_add]; simp [shp, h2, one_add_one_eq_two]
    rw [e1]
    refine Padd _ _ (Pq _ (shp_isW hi _ _ _ _) ?_) (Pq _ (shp_isW hi _ _ _ _) ?_) <;>
      (rw [Q_shp]; simp)
  have Pterm : ∀ p : Idx (m + 1), P (Pi.single p (w p)) := by
    intro p
    rcases eq_zero_or_one_of_card_two hc2 (w p) with h0 | h1
    · rw [h0, Pi.single_zero]; exact P0
    · rw [h1]
      rcases p with i | i | a
      · by_cases hi : i = 0
        · subst hi; rw [hw.1] at h1; exact absurd h1 zero_ne_one
        · exact Pe i hi
      · by_cases hi : i = 0
        · subst hi; rw [hw.2] at h1; exact absurd h1 zero_ne_one
        · exact Pf i hi
      · fin_cases a
        · exact Pa0
        · exact Pa1
  have hsum : P (∑ p, Pi.single p (w p)) :=
    Finset.sum_induction _ P Padd P0 (fun p _ => Pterm p)
  rw [Finset.univ_sum_single] at hsum
  obtain ⟨hx, hm⟩ := hsum
  exact hm

end CFSG.LeanEval.Ore.OmegaMinus
