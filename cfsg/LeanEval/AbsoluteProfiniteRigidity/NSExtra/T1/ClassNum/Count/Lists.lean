module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Sigma

/-!
# Counting lists of pieces

Lists of pieces of positive dimension and total dimension `N`, when there are at most `r ^ d`
pieces of dimension `d`, number at most `(2 * r) ^ N`.

Blueprint node: step C (counting), item 4 of `BLUEPRINT-ClassNumber.md` ("`#types ≤ Σ_{compositions
of N} ∏ …  ≤ 2^N (2q³)^N`").  Main results: `PieceLists` and `finite_pieceLists_card_le`.
Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963); input to Nikolov–Segal,
Ann. of Math. 165 (2007), arXiv:1102.3037.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

/-- lists of pieces of positive dimension with total dimension N -/
def PieceLists (P : ℕ → Type*) (N : ℕ) : Type _ :=
  {l : List (Σ d, P d) // (∀ x ∈ l, 0 < x.1) ∧ (l.map Sigma.fst).sum = N}

private theorem sum_two_pow_le (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), 2 ^ (N - k) ≤ 2 ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have : ∀ k ∈ Finset.range (N + 1), 2 ^ (N + 1 - (k + 1)) = 2 ^ (N - k) := by
      intro k _; rw [Nat.add_sub_add_right]
    rw [Finset.sum_congr rfl this]
    simp only [Nat.sub_zero]
    have : 2 ^ (N + 1 + 1) = 2 ^ (N + 1) + 2 ^ (N + 1) := by ring
    omega

/-- Splitting off the first piece. -/
private def PieceLists.split {P : ℕ → Type*} {N : ℕ} :
    PieceLists P (N + 1) → Σ k : Fin (N + 1), P (k + 1) × PieceLists P (N - k)
  | ⟨[], h⟩ => absurd h.2 (by simp)
  | ⟨⟨0, p⟩ :: _, h⟩ => absurd (h.1 ⟨0, p⟩ (by simp)) (lt_irrefl 0)
  | ⟨⟨k + 1, p⟩ :: t, h⟩ =>
    ⟨⟨k, by have := h.2; simp at this; omega⟩, p,
      ⟨t, fun x hx => h.1 x (by simp [hx]), by have := h.2; simp at this ⊢; omega⟩⟩

private theorem PieceLists.split_injective {P : ℕ → Type*} {N : ℕ} :
    Function.Injective (PieceLists.split (P := P) (N := N)) := by
  rintro ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ h
  match l₁, h₁, l₂, h₂, h with
  | [], h₁, _, _, _ => exact absurd h₁.2 (by simp)
  | ⟨0, p⟩ :: _, h₁, _, _, _ => exact absurd (h₁.1 ⟨0, p⟩ (by simp)) (lt_irrefl 0)
  | ⟨k + 1, p⟩ :: t, h₁, [], h₂, _ => exact absurd h₂.2 (by simp)
  | ⟨k + 1, p⟩ :: t, h₁, ⟨0, q⟩ :: _, h₂, _ => exact absurd (h₂.1 ⟨0, q⟩ (by simp)) (lt_irrefl 0)
  | ⟨k + 1, p⟩ :: t, h₁, ⟨k' + 1, p'⟩ :: t', h₂, h =>
    simp only [PieceLists.split, Sigma.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- If there are at most `r ^ d` pieces of dimension `d`, there are finitely many piece lists of
total dimension `N`, and at most `(2 * r) ^ N` of them. -/
theorem finite_pieceLists_card_le {P : ℕ → Type*} [∀ d, Finite (P d)] (r : ℕ)
    (hP : ∀ d, Nat.card (P d) ≤ r ^ d) (N : ℕ) :
    Finite (PieceLists P N) ∧ Nat.card (PieceLists P N) ≤ (2 * r) ^ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · have : Subsingleton (PieceLists P 0) := by
        refine ⟨fun ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ => ?_⟩
        have e : ∀ l : List (Σ d, P d), (∀ x ∈ l, 0 < x.1) → (l.map Sigma.fst).sum = 0 →
            l = [] := by
          intro l h1 h2
          cases l with
          | nil => rfl
          | cons x t =>
            have := h1 x (by simp); simp at h2; omega
        exact Subtype.ext ((e _ h₁.1 h₁.2).trans (e _ h₂.1 h₂.2).symm)
      have hne : Nonempty (PieceLists P 0) := ⟨⟨[], by simp⟩⟩
      refine ⟨inferInstance, ?_⟩
      have : Nat.card (PieceLists P 0) = 1 := Nat.card_unique
      simp [this]
    · have hfin : ∀ k : Fin (N + 1), Finite (PieceLists P (N - k)) :=
        fun k => (ih (N - k) (by omega)).1
      haveI : ∀ k : Fin (N + 1), Finite (P (k + 1) × PieceLists P (N - k)) :=
        fun k => have := hfin k; inferInstance
      haveI : Finite (Σ k : Fin (N + 1), P (k + 1) × PieceLists P (N - k)) := inferInstance
      refine ⟨Finite.of_injective _ PieceLists.split_injective, ?_⟩
      refine (Nat.card_le_card_of_injective _ PieceLists.split_injective).trans ?_
      rw [Nat.card_sigma]
      have hk : ∀ k : Fin (N + 1), Nat.card (P (k + 1) × PieceLists P (N - k)) ≤
          r ^ (N + 1) * 2 ^ (N - k) := by
        intro k
        rw [Nat.card_prod]
        have h1 := hP ((k : ℕ) + 1)
        have h2 := (ih (N - (k : ℕ)) (by omega)).2
        calc _ ≤ r ^ ((k : ℕ) + 1) * (2 * r) ^ (N - (k : ℕ)) := Nat.mul_le_mul h1 h2
          _ = r ^ ((k : ℕ) + 1) * (r ^ (N - (k : ℕ)) * 2 ^ (N - (k : ℕ))) := by rw [mul_pow]; ring
          _ = r ^ (N + 1) * 2 ^ (N - (k : ℕ)) := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            have := k.2; omega
      calc _ ≤ ∑ k : Fin (N + 1), r ^ (N + 1) * 2 ^ (N - (k : ℕ)) := Finset.sum_le_sum fun k _ => hk k
        _ = r ^ (N + 1) * ∑ k ∈ Finset.range (N + 1), 2 ^ (N - k) := by
          rw [← Finset.mul_sum, Finset.sum_range]
        _ ≤ r ^ (N + 1) * 2 ^ (N + 1) := Nat.mul_le_mul_left _ (sum_two_pow_le N)
        _ = (2 * r) ^ (N + 1) := by rw [mul_pow, mul_comm]

end NikolovSegal.KeyThm.T1.ClassNum
