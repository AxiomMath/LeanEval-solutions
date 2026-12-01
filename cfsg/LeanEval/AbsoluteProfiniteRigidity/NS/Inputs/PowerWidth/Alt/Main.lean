module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Alt.Chain
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! # Alternating groups (node `pw-alt`); see `tasks/pw-alt.md` for the argument.

Every `σ ∈ Aₙ` is `ι₁ ι₂` with involutions (`Invol.lean`); after correcting by transpositions this is a
product of four even involutions, and an even involution is a product of four `q`-th powers
(`Chain.lean`, via the Klein-group model of `Model.lean`). So `h = 16` and `n₀ = 16 q + 40`. -/

public section

namespace NikolovSegal.PowerWidth

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem invol_mul_swap_comm {ι : Perm α} (h : ι * ι = 1) (x : α) :
    ι * swap x (ι x) = swap x (ι x) * ι := by
  have hx : ι (ι x) = x := by simpa using congrArg (fun f : Perm α => f x) h
  rw [mul_swap_eq_swap_mul, hx, swap_comm]

/-- Correct an odd involution to an even one by a transposition. -/
theorem exists_even_invol_of_odd {ι : Perm α} (h : ι * ι = 1) (hs : sign ι = -1) :
    ∃ x : α, ι x ≠ x ∧ ∃ A : Perm α, A * A = 1 ∧ sign A = 1 ∧ ι = A * swap x (ι x) ∧ ι = swap x (ι x) * A := by
  have : ∃ x, ι x ≠ x := by
    by_contra hcon
    push Not at hcon
    have : ι = 1 := Perm.ext hcon
    rw [this] at hs
    simp at hs
  obtain ⟨x, hx⟩ := this
  refine ⟨x, hx, ι * swap x (ι x), ?_, ?_, ?_, ?_⟩
  · have hc := invol_mul_swap_comm h x
    calc ι * swap x (ι x) * (ι * swap x (ι x)) = ι * (swap x (ι x) * ι) * swap x (ι x) := by group
      _ = ι * (ι * swap x (ι x)) * swap x (ι x) := by rw [hc]
      _ = 1 := by rw [← mul_assoc, h, one_mul, swap_mul_self]
  · rw [map_mul, hs, sign_swap hx.symm]; decide
  · rw [mul_assoc, swap_mul_self, mul_one]
  · rw [← mul_assoc, ← invol_mul_swap_comm h x, mul_assoc, swap_mul_self, mul_one]

theorem isPowProdA_sixteen {q : ℕ} (hq : 0 < q) (hn : 16 * q + 40 ≤ Fintype.card α) {σ : Perm α}
    (hσ : sign σ = 1) : IsPowProdA q 16 σ := by
  obtain ⟨ι₁, ι₂, h1, h2, hσe⟩ := exists_two_involutions σ
  rw [hσe, map_mul] at hσ
  rcases Int.units_eq_one_or (sign ι₁) with e1 | e1
  · have e2 : sign ι₂ = 1 := by rw [e1, one_mul] at hσ; exact hσ
    rw [hσe]
    exact ((isPowProdA_four_of_invol hq h1 e1 hn).mul
      (isPowProdA_four_of_invol hq h2 e2 hn)).mono (by norm_num)
  · have e2 : sign ι₂ = -1 := by
      rcases Int.units_eq_one_or (sign ι₂) with e2 | e2
      · rw [e1, e2] at hσ; exact absurd hσ (by decide)
      · exact e2
    obtain ⟨x, hx, A, hA, hAs, hιA, -⟩ := exists_even_invol_of_odd h1 e1
    obtain ⟨y, hy, B, hB, hBs, -, hιB⟩ := exists_even_invol_of_odd h2 e2
    set s := swap x (ι₁ x) with hs
    set s' := swap y (ι₂ y) with hs'
    -- two points outside `{x, ι₁ x, y, ι₂ y}`
    have hF : 1 < ({x, ι₁ x, y, ι₂ y}ᶜ : Finset α).card := by
      have := Finset.card_le_four (a := x) (b := ι₁ x) (c := y) (d := ι₂ y)
      rw [Finset.card_compl]; omega
    obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.1 hF
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at he hf
    set w := swap e f with hw
    have hww : w * w = 1 := swap_mul_self _ _
    have hdis : s.Disjoint w := disjoint_swap_swap (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨hx.symm, Ne.symm he.1, Ne.symm hf.1⟩, ⟨Ne.symm he.2.1, Ne.symm hf.2.1⟩, hef, by simp⟩)
    have hdis' : s'.Disjoint w := disjoint_swap_swap (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨hy.symm, Ne.symm he.2.2.1, Ne.symm hf.2.2.1⟩, ⟨Ne.symm he.2.2.2, Ne.symm hf.2.2.2⟩, hef, by simp⟩)
    have hsw : s * w = w * s := hdis.commute.eq
    have hsw' : s' * w = w * s' := hdis'.commute.eq
    have hsw_inv : (s * w) * (s * w) = 1 := by
      calc s * w * (s * w) = s * (w * s) * w := by group
        _ = s * (s * w) * w := by rw [hsw]
        _ = 1 := by rw [← mul_assoc, swap_mul_self, one_mul, hww]
    have hsw_inv' : (w * s') * (w * s') = 1 := by
      calc w * s' * (w * s') = w * (s' * w) * s' := by group
        _ = w * (w * s') * s' := by rw [hsw']
        _ = 1 := by rw [← mul_assoc, hww, one_mul, swap_mul_self]
    have hsx : x ≠ ι₁ x := hx.symm
    have hsy : y ≠ ι₂ y := hy.symm
    have hef' : e ≠ f := hef
    have sg1 : sign (s * w) = 1 := by
      rw [map_mul, hs, hw, sign_swap hsx, sign_swap hef']; decide
    have sg2 : sign (w * s') = 1 := by
      rw [map_mul, hs', hw, sign_swap hsy, sign_swap hef']; decide
    have hσ' : σ = A * (s * w) * (w * s') * B := by
      rw [hσe]
      calc ι₁ * ι₂ = (A * s) * (s' * B) := congrArg₂ (· * ·) hιA ‹_›
        _ = A * (s * w) * (w * s') * B := by
          rw [show A * (s * w) * (w * s') * B = A * s * (w * w) * s' * B by group, hww, mul_one]
          group
    rw [hσ']
    exact (((isPowProdA_four_of_invol hq hA hAs hn).mul
      (isPowProdA_four_of_invol hq hsw_inv sg1 hn)).mul
      (isPowProdA_four_of_invol hq hsw_inv' sg2 hn)).mul
      (isPowProdA_four_of_invol hq hB hBs hn)

theorem alt_powWidth (q : ℕ) (hq : 0 < q) : ∃ n₀ h : ℕ, ∀ n : ℕ, n₀ ≤ n →
    PowWidthLE (alternatingGroup (Fin n)) q h := by
  refine ⟨16 * q + 40, 16, fun n hn g => ?_⟩
  have := isPowProdA_sixteen hq (α := Fin n) (by simpa using hn)
    (mem_alternatingGroup.1 g.2)
  obtain ⟨hσ, p⟩ := this
  exact p

end NikolovSegal.PowerWidth
