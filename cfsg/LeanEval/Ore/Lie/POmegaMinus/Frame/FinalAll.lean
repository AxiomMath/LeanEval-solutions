module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.Final
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.EichTwo3

/-!
# `frame_exists` for every finite field and every `m ≥ 1`

For `|K| ≥ 3` this is `frame_exists_ge`; for `|K| = 2` it is `frame_ind_gen` with the `𝔽₂` pivot
lemma (`pivot_exists_any`) and the `𝔽₂` Eichler-in-`Ω` lemmas (`eich_all_mem_omega`).
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem frame_exists_two [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0)
    (hc2 : Nat.card K = 2) (hm : 1 ≤ m)
    (g : GL (Idx m) K) (hg : g ∈ OmegaM m K b c) (hgZ : g ∉ StatedScalars (Idx m) K) :
    ∃ k ∈ Iso m K b c, FrameCond b c g k ∧ FramePGood g k := by
  have h2 := char_two_of_card_two hc2
  obtain ⟨k, hk, h⟩ := frame_ind_gen b c hbc
    (fun m hm g hgI hgZ => by
      obtain ⟨k, hk, hp⟩ := pivot_exists_any b c hbc hm g hgI hgZ
      exact ⟨k, hk, hp, fun h => absurd h2 h⟩)
    (fun m hm w h => ⟨eich_all_mem_omega b c hbc hc2 (F0 m) (Q_F0 b c)
        (fun w hw => Bf_F0_W b c hw) (w := w) h,
      eich_all_mem_omega b c hbc hc2 (E0 m) (Q_E0 b c) (fun w hw => Bf_E0_W b c hw) (w := w) h⟩)
    (fun m hm M hM h => omegaMinus_hS b c hbc m hm M hM h) m hm g hg hgZ
  exact ⟨k, iso_of_isoG' b c hk, h⟩

theorem frame_exists_all [Finite K] (b c : K) (hbc : ∀ t : K, t ^ 2 + b * t + c ≠ 0)
    (hm : 1 ≤ m)
    (g : GL (Idx m) K) (hg : g ∈ OmegaM m K b c) (hgZ : g ∉ StatedScalars (Idx m) K) :
    ∃ k ∈ Iso m K b c, FrameCond b c g k ∧ FramePGood g k := by
  by_cases hc2 : Nat.card K = 2
  · exact frame_exists_two b c hbc hc2 hm g hg hgZ
  · have : 2 ≤ Nat.card K := Finite.one_lt_card
    exact frame_exists_ge b c hbc (by omega) hm g hg hgZ

end CFSG.LeanEval.Ore.OmegaMinus
