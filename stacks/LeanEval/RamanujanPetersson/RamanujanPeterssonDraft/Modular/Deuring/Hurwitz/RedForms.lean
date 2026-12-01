module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Hurwitz.Reduction

set_option maxSynthPendingDepth 3

/-!
# The finite set of reduced forms of discriminant `D`

`redForms_hz D` is the index set in the definition of `hurwitz D`; `hurwitz D = ∑_{Q ∈ redForms_hz D} w(Q)`.
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

/-- The weight of a form (as in `hurwitz`). -/
noncomputable def wt (Q : QForm) : ℚ := hurwitzWeight Q.1 Q.2.1 Q.2.2

/-- Reduced forms of discriminant `D` (`4ac - b² = D`). -/
def redForms_hz (D : ℤ) : Finset QForm :=
  (Finset.Icc (1 : ℤ) D ×ˢ Finset.Icc (-D) D ×ˢ Finset.Icc (1 : ℤ) D).filter
    fun x => IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = D

theorem hurwitz_eq_sum_hz (D : ℤ) (hD : 0 < D) : hurwitz D = ∑ Q ∈ redForms_hz D, wt Q := by
  unfold hurwitz redForms_hz wt
  rw [if_neg hD.ne']

theorem mem_redForms_hz {D : ℤ} (hD : 0 < D) {Q : QForm} :
    Q ∈ redForms_hz D ↔ IsReducedForm Q.1 Q.2.1 Q.2.2 ∧ Q.disc = D := by
  obtain ⟨a, b, c⟩ := Q
  unfold redForms_hz QForm.disc
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨⟨ha, hb, hac, hbd⟩, h2⟩
    have hb' := abs_le.1 hb
    refine ⟨⟨⟨ha, ?_⟩, ⟨?_, ?_⟩, ⟨by omega, ?_⟩⟩, ⟨ha, hb, hac, hbd⟩, h2⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

theorem redW_eq (Q : QForm) : redW Q = if IsReducedForm Q.1 Q.2.1 Q.2.2 then wt Q else 0 := rfl

end RamanujanPetersson
