module

public import LeanEval.Ore.Lie.PSU.Small2.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# N4 (part): `NonPrimary` of a block-triangular matrix with a `2 × 2` block with distinct eigenvalues
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K]

/-- `f ≠ 0`, `t₁ ≠ t₂`: `f * ((X - t₁)(X - t₂))` splits into two coprime factors of positive degree
(split off the `(X - t₁)`-primary part, `Polynomial.rootMultiplicity`). -/
theorem exists_coprime_split {f : K[X]} (hf : f ≠ 0) {t₁ t₂ : K} (h : t₁ ≠ t₂) :
    ∃ p r : K[X], IsCoprime p r ∧ 0 < p.natDegree ∧ 0 < r.natDegree ∧
      f * ((X - Polynomial.C t₁) * (X - Polynomial.C t₂)) = p * r := by
  set k := f.rootMultiplicity t₁
  set g := f /ₘ (X - Polynomial.C t₁) ^ k with hgdef
  have hfg : f = (X - Polynomial.C t₁) ^ k * g := by
    exact (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq f t₁).symm
  have hgd : ¬ (X - Polynomial.C t₁) ∣ g := by
    rw [Polynomial.dvd_iff_isRoot]
    exact Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero t₁ hf
  have hg0 : g ≠ 0 := by
    intro h0
    exact hgd (h0 ▸ dvd_zero _)
  have hX : (X - Polynomial.C t₁) ∣ (X - Polynomial.C t₂) → False := by
    intro hd
    rw [Polynomial.dvd_iff_isRoot] at hd
    simp [Polynomial.IsRoot, sub_eq_zero] at hd
    exact h hd
  have hcop : IsCoprime (X - Polynomial.C t₁) (g * (X - Polynomial.C t₂)) := by
    rw [(Polynomial.irreducible_X_sub_C t₁).coprime_iff_not_dvd]
    intro hd
    rcases (Polynomial.prime_X_sub_C t₁).dvd_or_dvd hd with h1 | h1
    · exact hgd h1
    · exact hX h1
  refine ⟨(X - Polynomial.C t₁) ^ (k + 1), g * (X - Polynomial.C t₂), hcop.pow_left, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]; omega
  · rw [Polynomial.natDegree_mul hg0 (Polynomial.X_sub_C_ne_zero t₂),
      Polynomial.natDegree_X_sub_C]; omega
  · rw [hfg]; ring

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- upper block triangular with a `2 × 2` corner of distinct eigenvalues is nonprimary -/
theorem nonPrimary_fromBlocks_tri (Bm : Matrix κ κ K) (Dm : Matrix κ (Fin 2) K)
    (T : Matrix (Fin 2) (Fin 2) K) {t₁ t₂ : K} (h : t₁ ≠ t₂)
    (hT : T.charpoly = (X - Polynomial.C t₁) * (X - Polynomial.C t₂)) :
    NonPrimary (Matrix.fromBlocks Bm Dm 0 T) := by
  have hm : Bm.charpoly ≠ 0 := (Matrix.charpoly_monic Bm).ne_zero
  obtain ⟨p, r, hc, hp, hr, he⟩ := exists_coprime_split hm h
  refine ⟨p, r, hc, hp, hr, ?_⟩
  rw [Matrix.charpoly_fromBlocks_zero₂₁, hT, he]

theorem nonPrimary_reindex {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (e : κ ≃ κ')
    (M : Matrix κ κ K) : NonPrimary (Matrix.reindex e e M) ↔ NonPrimary M := by
  unfold NonPrimary
  rw [Matrix.charpoly_reindex]

end CFSG.LeanEval.Ore.GLNielsen
