import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiniteCounting

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Reindex the frozen norm cutoff by its finitely many monic degree strata. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial BigOperators

variable {F : Type*} [Field F] [Finite F]

/-- Between two consecutive powers of the field cardinality, the norm cutoff
contains exactly the monic polynomials whose natural degree is at most `D`. -/
theorem mem_monicBounded_iff_natDegree_le {D : ℕ} {X : ℝ}
    (hlower : (Nat.card F : ℝ) ^ D ≤ X)
    (hupper : X < (Nat.card F : ℝ) ^ (D + 1)) {f : F[X]} :
    f ∈ monicBounded F X ↔ f.Monic ∧ f.natDegree ≤ D := by
  let := Fintype.ofFinite F
  have hq : (1 : ℝ) < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hnorm (hf : f.Monic) : ‖f‖ = (Nat.card F : ℝ) ^ f.natDegree := by
    change ((Ideal.span {f}).cardQuot : ℝ) = _
    rw [cardQuot_span_eq_pow_natDegree hf.ne_zero, Nat.cast_pow]
  constructor
  · rintro ⟨hf, hX⟩
    refine ⟨hf, Nat.lt_succ_iff.mp ?_⟩
    apply (pow_lt_pow_iff_right₀ hq).mp
    rw [← hnorm hf]
    exact hX.trans_lt hupper
  · rintro ⟨hf, hd⟩
    refine ⟨hf, ?_⟩
    rw [hnorm hf]
    exact (pow_le_pow_right₀ hq.le hd).trans hlower

/-- Decomposition of the frozen norm cutoff into its finite degree strata. -/
def monicBoundedEquivSigma {D : ℕ} {X : ℝ}
    (hlower : (Nat.card F : ℝ) ^ D ≤ X)
    (hupper : X < (Nat.card F : ℝ) ^ (D + 1)) :
    monicBounded F X ≃
      (d : Fin (D + 1)) × {f : F[X] // f.Monic ∧ f.natDegree = (d : ℕ)} where
  toFun f := ⟨⟨f.val.natDegree, Nat.lt_succ_of_le
      ((mem_monicBounded_iff_natDegree_le hlower hupper).mp f.prop).2⟩,
    f.val, f.prop.1, rfl⟩
  invFun g := ⟨g.2.val, (mem_monicBounded_iff_natDegree_le hlower hupper).mpr
    ⟨g.2.prop.1, g.2.prop.2.trans_le (Nat.le_of_lt_succ g.1.isLt)⟩⟩
  left_inv f := rfl
  right_inv g := by
    rcases g with ⟨⟨d, hd⟩, f, hm, hdeg⟩
    dsimp at hdeg
    subst d
    rfl

/-- A sum up to a real norm cutoff is the sum of its monic degree-stratum sums. -/
theorem tsum_monicBounded_eq_sum_range {A : Type*} [AddCommMonoid A]
    [TopologicalSpace A] {D : ℕ} {X : ℝ}
    (hlower : (Nat.card F : ℝ) ^ D ≤ X)
    (hupper : X < (Nat.card F : ℝ) ^ (D + 1)) (a : F[X] → A) :
    (∑' f : monicBounded F X, a f) =
      ∑ d ∈ Finset.range (D + 1), ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, a f := by
  classical
  let : ∀ d : ℕ, Fintype {f : F[X] // f.Monic ∧ f.natDegree = d} :=
    fun d ↦ Fintype.ofFinite _
  let e := monicBoundedEquivSigma hlower hupper
  calc
    (∑' f : monicBounded F X, a f) =
        ∑' g : (d : Fin (D + 1)) × {f : F[X] // f.Monic ∧ f.natDegree = (d : ℕ)},
          a g.2 := (e.symm.tsum_eq (fun f ↦ a f)).symm
    _ = ∑ d : Fin (D + 1),
        ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = (d : ℕ)}, a f := by
      simp only [tsum_fintype, Fintype.sum_sigma]
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun d : ℕ ↦ ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, a f) (D + 1)

end ChowlaAndTwinPrimeOverFqT
