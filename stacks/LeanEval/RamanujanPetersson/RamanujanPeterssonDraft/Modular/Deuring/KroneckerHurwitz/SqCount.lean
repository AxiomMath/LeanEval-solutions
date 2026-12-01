module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.KroneckerHurwitz.Sums

set_option maxSynthPendingDepth 3

/-!
# Kronecker–Hurwitz: counting the square roots
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset

theorem sq_count {N : ℕ} (hN : N ≠ 0) :
    ((Icc (-(2 * N : ℤ)) (2 * N)).filter (fun t : ℤ => t * t = 4 * N)).card =
      2 * ((Dv N).filter (fun g : ℤ => g * g = (N : ℤ))).card := by
  have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  by_cases h : ∃ s : ℤ, s * s = N
  · obtain ⟨s, hs⟩ := h
    have hs' : |s| * |s| = N := by rw [← abs_mul, abs_mul_self]; exact hs
    have hpos : 0 < |s| := by
      rcases (abs_nonneg s).lt_or_eq with h | h
      · exact h
      · rw [← h] at hs'; omega
    have hle : |s| ≤ N := by nlinarith
    have e1 : (Dv N).filter (fun g : ℤ => g * g = (N : ℤ)) = {|s|} := by
      ext g
      simp only [mem_filter, mem_singleton, mem_Dv hN]
      constructor
      · rintro ⟨⟨hg, _⟩, hgg⟩
        have : g * g = |s| * |s| := by rw [hgg, hs']
        rcases mul_self_eq_mul_self_iff.1 this with h | h
        · exact h
        · omega
      · rintro rfl
        exact ⟨⟨hpos, ⟨|s|, hs'.symm⟩⟩, hs'⟩
    have e2 : (Icc (-(2 * N : ℤ)) (2 * N)).filter (fun t : ℤ => t * t = 4 * N) =
        {2 * |s|, -(2 * |s|)} := by
      ext t
      simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, htt⟩
        have : t * t = (2 * |s|) * (2 * |s|) := by rw [htt]; nlinarith
        rcases mul_self_eq_mul_self_iff.1 this with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, by nlinarith⟩
        · exact ⟨⟨by omega, by omega⟩, by nlinarith⟩
    rw [e1, e2, card_singleton, card_pair (by omega)]
  · have e1 : (Dv N).filter (fun g : ℤ => g * g = (N : ℤ)) = ∅ := by
      refine filter_eq_empty_iff.2 (fun g _ hgg => h ⟨g, hgg⟩)
    have e2 : (Icc (-(2 * N : ℤ)) (2 * N)).filter (fun t : ℤ => t * t = 4 * N) = ∅ := by
      refine filter_eq_empty_iff.2 (fun t _ htt => ?_)
      rcases Int.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
      · apply h
        refine ⟨s, ?_⟩
        subst hs
        nlinarith
      · subst hs
        obtain ⟨u, hu⟩ : ∃ u, u = s * s + s := ⟨_, rfl⟩
        have : 4 * u + 1 = 4 * N := by rw [hu]; nlinarith
        omega
    rw [e1, e2]; simp

end RamanujanPetersson.KH
