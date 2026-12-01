module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.KroneckerHurwitz.FormsPw
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.KroneckerHurwitz.Sums
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.KroneckerHurwitz.SqCount

set_option maxSynthPendingDepth 3

/-!
# Kronecker–Hurwitz: from `hurwitz` to reduced-form triples
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Finset

theorem red_bounds {a b c : ℤ} (h : IsReducedForm a b c) :
    3 * a ≤ 4 * a * c - b ^ 2 ∧ 3 * c ≤ 4 * a * c - b ^ 2 ∧ |b| ≤ a ∧ 0 < a ∧ a ≤ c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  have hb : b ^ 2 ≤ a ^ 2 := by
    have := sq_abs b
    nlinarith [abs_nonneg b]
  refine ⟨by nlinarith, by nlinarith, h2, h1, h3⟩

/-- A big box containing all reduced forms of discriminant `≥ -4N`. -/
def BIG (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Icc 1 (4 * (N : ℤ)) ×ˢ Icc (-(4 * (N : ℤ))) (4 * N) ×ˢ Icc 1 (4 * (N : ℤ))

/-- The predicate on `(a, b, c)` for a given `t`. -/
def Pred (N : ℕ) (t : ℤ) (y : ℤ × ℤ × ℤ) : Prop :=
  IsReducedForm y.1 y.2.1 y.2.2 ∧ 4 * y.1 * y.2.2 - y.2.1 ^ 2 = 4 * (N : ℤ) - t ^ 2

instance (N : ℕ) (t : ℤ) : DecidablePred (Pred N t) := fun y => by unfold Pred; infer_instance

theorem hurwitz_eq (N : ℕ) (t : ℤ) :
    hurwitz (4 * (N : ℤ) - t ^ 2) =
      (∑ y ∈ (BIG N).filter (Pred N t), hurwitzWeight y.1 y.2.1 y.2.2) +
        (if t * t = 4 * (N : ℤ) then -1 / 12 else 0) := by
  by_cases hD : 4 * (N : ℤ) - t ^ 2 = 0
  · have h0 : (BIG N).filter (Pred N t) = ∅ := by
      refine filter_eq_empty_iff.2 (fun y _ hy => ?_)
      obtain ⟨hr, he⟩ := hy
      have := (red_bounds hr).1
      have := (red_bounds hr).2.2.2.1
      omega
    rw [h0, sum_empty, zero_add, hurwitz, if_pos hD, if_pos (by nlinarith)]
  · have htt : ¬ t * t = 4 * (N : ℤ) := fun h => hD (by nlinarith)
    rw [if_neg htt, add_zero, hurwitz, if_neg hD]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [mem_filter, mem_product, mem_Icc, Pred, BIG]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, hr, he⟩
      have := sq_nonneg t
      refine ⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩, ⟨h5, by omega⟩⟩, hr, he⟩
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, hr, he⟩
      have hb := red_bounds hr
      have := abs_le.1 hb.2.2.1
      refine ⟨⟨⟨h1, by omega⟩, ⟨by omega, by omega⟩, ⟨h5, by omega⟩⟩, hr, he⟩

end RamanujanPetersson.KH
