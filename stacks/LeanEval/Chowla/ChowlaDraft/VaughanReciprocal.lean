import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalTypeIISupport
import LeanEval.Chowla.ChowlaDraft.ReciprocalTypeIOuter
import LeanEval.Chowla.ChowlaDraft.VaughanDegreeDecomposition

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Vaughan identity for reciprocal sums

The exact Vaughan identity retaining original-modulus support, with the common scalar normalization of Type I and Type II rows.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]

/-- Vaughan's exact identity retains the original-modulus support and uses the actual coefficients. -/
theorem reciprocal_mobius_vaughan_decomposition (C N : F[X])
    (ψ : AddChar (AdjoinRoot C) ℂ) (U d : ℕ) (hU : 2*U< d) :
    (∑' f : {f : MonicDegree F d // IsCoprime f.val (C*N)},
      (moebius f.val.val : ℂ)*ψ (Ring.inverse (AdjoinRoot.mk C f.val.val))) =
      -(∑ k ∈ Finset.range (2*U+1),
        reciprocalTypeIRow C N ψ 1 (vaughanShortCoefficient U) d k) +
      ∑ k ∈ (Finset.range (d+1)).filter (fun k => U< k ∧ U< d-k),
        reciprocalTypeII C N ψ 1 (fun f => (moebius f : ℂ))
          (vaughanLongCoefficient U) k (d-k) := by
  have hUd : U< d := by omega
  have hv := vaughan_degree_decomposition (F := F) U d hUd
    (fun f : F[X] => if IsCoprime (C*N) f then ψ (Ring.inverse (AdjoinRoot.mk C f)) else 0)
  have he : (∑' f : {f : MonicDegree F d // IsCoprime f.val (C*N)},
      (moebius f.val.val : ℂ)*ψ (Ring.inverse (AdjoinRoot.mk C f.val.val))) =
      ∑' f : MonicDegree F d, (moebius f.val : ℂ)*
        (if IsCoprime (C*N) f.val then ψ (Ring.inverse (AdjoinRoot.mk C f.val)) else 0) := by
    have hh := tsum_subtype {f : MonicDegree F d | IsCoprime f.val (C*N)}
      (fun f => (moebius f.val : ℂ)*ψ (Ring.inverse (AdjoinRoot.mk C f.val)))
    refine hh.trans ?_
    apply tsum_congr
    intro f
    by_cases hf : IsCoprime f.val (C*N)
    · simp [hf,hf.symm]
    · have hn : ¬IsCoprime (C*N) f.val := fun h => hf h.symm
      simp [hf,hn]
  rw [he,hv,Nat.min_eq_left hU.le]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [reciprocalTypeIRow_eq_double_sum]
    apply tsum_congr
    intro f
    apply tsum_congr
    intro g
    split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro k _
    unfold reciprocalTypeII
    apply tsum_congr
    intro f
    apply tsum_congr
    intro g
    split_ifs <;> simp

/-- Exact short coefficient recovery factors one common scalar from each Type I row. -/
theorem reciprocalTypeIRow_coefficient_recovery (C N : F[X])
    (ψ : AddChar (AdjoinRoot C) ℂ) (b : AdjoinRoot C) (U d k : ℕ)
    (hk : k≤ d) (E : ℂ) (α : F[X] → ℂ)
    (hα : ∀ f : F[X], f.Monic → f.natDegree≤ d → vaughanShortCoefficient U f=E*α f) :
    reciprocalTypeIRow C N ψ b (vaughanShortCoefficient U) d k =
      E*reciprocalTypeIRow C N ψ b α d k := by
  let := Fintype.ofFinite (MonicDegree F k)
  unfold reciprocalTypeIRow
  simp only [tsum_fintype,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  have hf := hα f.val f.prop.1 (by rwa [f.prop.2])
  split_ifs <;> simp only [hf,mul_assoc,mul_zero]

/-- Exact long coefficient recovery factors the same scalar from each Type II row. -/
theorem reciprocalTypeII_coefficient_recovery (C N : F[X])
    (ψ : AddChar (AdjoinRoot C) ℂ) (b : AdjoinRoot C) (U d s t : ℕ)
    (ht : t≤ d) (E : ℂ) (α β : F[X] → ℂ)
    (hβ : ∀ f : F[X], f.Monic → f.natDegree≤ d → vaughanLongCoefficient U f=E*β f) :
    reciprocalTypeII C N ψ b α (vaughanLongCoefficient U) s t =
      E*reciprocalTypeII C N ψ b α β s t := by
  let := Fintype.ofFinite (MonicDegree F s)
  let := Fintype.ofFinite (MonicDegree F t)
  unfold reciprocalTypeII
  simp only [tsum_fintype,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro g _
  have hg := hβ g.val g.prop.1 (by rwa [g.prop.2])
  split_ifs
  · rw [hg]
    ring
  · simp

/-- The common Vaughan normalization is exact, including the original coprime subtype. -/
theorem reciprocal_mobius_vaughan_normalized (C N : F[X])
    (ψ : AddChar (AdjoinRoot C) ℂ) (U d : ℕ) (hU : 2*U< d)
    (E : ℂ) (α β : F[X] → ℂ)
    (hα : ∀ f : F[X], f.Monic → f.natDegree≤ d → vaughanShortCoefficient U f=E*α f)
    (hβ : ∀ f : F[X], f.Monic → f.natDegree≤ d → vaughanLongCoefficient U f=E*β f) :
    (∑' f : {f : MonicDegree F d // IsCoprime f.val (C*N)},
      (moebius f.val.val : ℂ)*ψ (Ring.inverse (AdjoinRoot.mk C f.val.val))) =
      E*(-(∑ k ∈ Finset.range (2*U+1), reciprocalTypeIRow C N ψ 1 α d k) +
        ∑ k ∈ (Finset.range (d+1)).filter (fun k => U< k ∧ U< d-k),
          reciprocalTypeII C N ψ 1 (fun f => (moebius f : ℂ)) β k (d-k)) := by
  rw [reciprocal_mobius_vaughan_decomposition C N ψ U d hU,mul_add,mul_neg,
    Finset.mul_sum,Finset.mul_sum]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k hk
    exact reciprocalTypeIRow_coefficient_recovery C N ψ 1 U d k
      (by have hh := Finset.mem_range.mp hk; omega) E α hα
  · apply Finset.sum_congr rfl
    intro k _
    exact reciprocalTypeII_coefficient_recovery C N ψ 1 U d k (d-k)
      (Nat.sub_le _ _) E _ β hβ

end
end ChowlaAndTwinPrimeOverFqT
