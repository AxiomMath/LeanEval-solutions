module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.MonicDerivativeDistribution
public import LeanEval.Chowla.ChowlaDraft.PrincipalParityCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Counting actual derivative labels whose odd support is confined to prescribed factors. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial Filter
open scoped Topology

variable {F : Type*} [Field F]

/-- Every derivative of a monic degree-`d` polynomial has degree strictly below `d`.
This includes `d = 0`, when the derivative is zero. -/
theorem degree_monicDerivativeSet_lt {d : ℕ} (v : monicDerivativeSet F d) :
    v.val.degree < d := by
  obtain ⟨f, hf⟩ := v.property
  rw [← hf]
  simpa only [degree_eq_natDegree f.property.1.ne_zero, f.property.2] using
    degree_derivative_lt f.property.1.ne_zero

/-- Actual monic-degree derivative labels satisfying the nonzero principal-support condition. -/
def principalDerivativeLabels (d : ℕ) (M Q c : F[X]) : Set (monicDerivativeSet F d) :=
  {v | c + v.val * M ^ 2 ≠ 0 ∧ oddRadical (c + v.val * M ^ 2) ∣ M * Q}

variable [Finite F]

/-- Counting actual derivative labels costs no more than counting all degree-bounded candidates. -/
theorem card_principalDerivativeLabels_le (d : ℕ) (M Q c : F[X]) :
    Nat.card (principalDerivativeLabels d M Q c) ≤
      (principalParityCandidates d M Q c).ncard := by
  have hfin : (principalParityCandidates d M Q c).Finite := by
    apply (finite_degree_ball d (0 : F[X])).subset
    intro v hv
    change (v - 0).degree < d
    simpa only [sub_zero] using hv.1
  let : Finite (principalParityCandidates d M Q c) := hfin.to_subtype
  let e : principalDerivativeLabels d M Q c → principalParityCandidates d M Q c :=
    fun v => ⟨v.val.val, degree_monicDerivativeSet_lt v.val, v.property⟩
  have he : Function.Injective e := by
    intro v w h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : principalParityCandidates d M Q c => z.val) h
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective e he

/-- Uniform square-root-scale count for the actual derivative labels.
The constant does not depend on the offset or the affine/support moduli. -/
theorem principal_derivative_label_bound (B γ : ℝ) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (M Q c : F[X]), M.Monic → Q ≠ 0 →
      (M.natDegree : ℝ) + Q.natDegree ≤ B * d →
      (Nat.card (principalDerivativeLabels d M Q c) : ℝ) ≤
        C * (Nat.card F : ℝ) ^ ((1 / 2 + γ) * (d : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := principal_parity_candidate_bound (F := F) B γ hB hγ
  refine ⟨C, hC, fun d M Q c hM hQ hdeg => ?_⟩
  exact (Nat.cast_le.mpr (card_principalDerivativeLabels_le d M Q c)).trans
    (hb d M Q c hM hQ hdeg)

/-- For fixed moduli the same estimate is eventually valid in the degree, uniformly in the offset.
The constant is chosen before the moduli; only the threshold depends on them. -/
theorem principal_derivative_label_bound_eventually (γ : ℝ) (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M Q : F[X]), M.Monic → Q ≠ 0 →
      ∀ᶠ d : ℕ in atTop, ∀ c : F[X],
        (Nat.card (principalDerivativeLabels d M Q c) : ℝ) ≤
          C * (Nat.card F : ℝ) ^ ((1 / 2 + γ) * (d : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := principal_derivative_label_bound (F := F) 1 γ zero_le_one hγ
  refine ⟨C, hC, fun M Q hM hQ => ?_⟩
  filter_upwards [eventually_ge_atTop (M.natDegree + Q.natDegree)] with d hd
  intro c
  apply hb d M Q c hM hQ
  simpa only [one_mul, Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hd

end ChowlaAndTwinPrimeOverFqT
