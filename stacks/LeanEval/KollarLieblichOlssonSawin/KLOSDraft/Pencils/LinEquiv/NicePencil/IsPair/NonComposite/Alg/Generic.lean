module

public import Mathlib.FieldTheory.RatFunc.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite.Alg.Core

set_option maxSynthPendingDepth 3

/-!
# The unique place theorem for a field `L` over `k[X]` and `k(X)`

A version of the finite-degree statement where `L` is a field with `Algebra k[X] L`,
`u = algebraMap k[X] L X`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.NicePencil.IsPairProof.AlgCore

section Generic

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra k[X] L]
  [IsScalarTower k k[X] L]

theorem alg_C (c : k) : algebraMap k[X] L (C c) = algebraMap k L c := by
  rw [IsScalarTower.algebraMap_apply k k[X] L]; rfl

theorem mem_of_poly (W : ValuationSubring L) (hWk : ∀ c : k, algebraMap k L c ∈ W)
    (hX : algebraMap k[X] L X ∈ W) (r : k[X]) : algebraMap k[X] L r ∈ W := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, alg_C]
    exact mul_mem (hWk a) (pow_mem hX n)

theorem aeval_map_constantCoeff_eq (W : ValuationSubring L) (hWk : ∀ c : k, algebraMap k L c ∈ W)
    (hX : algebraMap k[X] L X ∈ W) (z : L) (hz : z ∈ W) (h : k[X][X]) :
    ∃ t ∈ W, aeval z (h.map constantCoeff) =
      eval₂ (algebraMap k[X] L) z h - algebraMap k[X] L X * t := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨t1, h1, e1⟩ := hp
    obtain ⟨t2, h2, e2⟩ := hq
    refine ⟨t1 + t2, add_mem h1 h2, ?_⟩
    rw [Polynomial.map_add, map_add, eval₂_add, e1, e2]
    ring
  | monomial n a =>
    obtain ⟨b, hb⟩ := Polynomial.X_dvd_sub_C (p := a)
    have hab : a = C (a.coeff 0) + X * b := by linear_combination hb
    refine ⟨algebraMap k[X] L b * z ^ n,
      mul_mem (mem_of_poly W hWk hX b) (pow_mem hz n), ?_⟩
    simp only [Polynomial.map_monomial, aeval_monomial, eval₂_monomial, constantCoeff_apply]
    conv_rhs => rw [hab]
    simp only [map_add, map_mul, alg_C]
    ring

theorem finrank_ratFunc_eq_one [CharZero k] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
    (W : ValuationSubring L) (hWk : ∀ c : k, algebraMap k L c ∈ W)
    (hWu : W.valuation (algebraMap k[X] L X) < 1)
    (hWunif : ∀ z : L, W.valuation z < 1 → W.valuation z ≤ W.valuation (algebraMap k[X] L X))
    (hres : ∀ z : L, z ∈ W → ∀ p : k[X], p ≠ 0 → W.valuation (aeval z p) < 1 →
      ∃ c : k, W.valuation (z - algebraMap k L c) < 1)
    (huniq : ∀ W' : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ W') →
      W'.valuation (algebraMap k[X] L X) < 1 → W' = W) :
    Module.finrank (RatFunc k) L = 1 := by
  have hX : algebraMap k[X] L X ∈ W := by
    rw [← ValuationSubring.valuation_le_one_iff]; exact hWu.le
  have hWR : ∀ r : k[X], algebraMap k[X] L r ∈ W := mem_of_poly W hWk hX
  haveI : Algebra.IsSeparable (RatFunc k) L := inferInstance
  haveI : (Ideal.span {(X : k[X])}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  refine finrank_eq_one_of_unique_place (R := k[X]) (K := RatFunc k) (L := L)
    (S := integralClosure k[X] L) X Polynomial.X_ne_zero inferInstance W hWR hWu hWunif ?_ ?_
  · intro s
    have hsW : algebraMap (integralClosure k[X] L) L s ∈ W := integral_mem W hWR s
    obtain ⟨h, hmon, hh⟩ := (s.2 : IsIntegral k[X] (s : L))
    obtain ⟨t, htW, ht⟩ := aeval_map_constantCoeff_eq W hWk hX (s : L) hsW h
    have hlt : W.valuation (aeval (s : L) (h.map constantCoeff)) < 1 := by
      rw [ht, hh, zero_sub, Valuation.map_neg, map_mul]
      have ht1 : W.valuation t ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 htW
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ht1) hWu
    obtain ⟨c, hc⟩ := hres _ hsW (h.map constantCoeff) (hmon.map _).ne_zero hlt
    exact ⟨C c, by rwa [alg_C]⟩
  · intro W' hW' h'
    exact huniq W' (fun c => by rw [← alg_C]; exact hW' _) h'

end Generic

end KLOS.NicePencil.IsPairProof.AlgCore

end
