module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Divisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LeanEval.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.DegreeTransport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Uncountable
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Main

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The topology determines linear equivalence (KLOS Theorem 1.5.2 / 8.9.13 / 6.0.1)

Let `X`, `Y` be normal, irreducible, projective over fields `K`, `L` of characteristic zero, and
assume the dimension hypotheses of Theorem 1.3.1. Then every homeomorphism `|X| ≅ |Y|` preserves
linear equivalence of Weil divisors.

Assembly (blueprint `B.md`): replace `K` by `k' = Γ(X, 𝒪_X)` (`exists_npVar`); get
`φ`-compatible ample degree functions from chapter 6 (uncountable case, `dim ≥ 2`) or chapter 8
(`r = 2`, `dim ≥ 4`; `r = 1`, `dim ≥ 3`, Hilbertian fields); conclude by 6.5.8
(`preservesPrincipal_of_degreeCompatible`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

/-- **Homeomorphisms preserve linear equivalence** (Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*, Theorem 8.9.13).
For normal projective varieties `X`, `Y` over fields of characteristic `0` with `dim X ≥ 4`, or
`dim X ≥ 3` and the fields finitely generated over `ℚ`, or `dim X ≥ 2` and the fields uncountable,
every homeomorphism `X ≃ₜ Y` sends principal Weil divisors to principal Weil divisors.  The proof
uses Bertini-type irreducibility results (C. Ji, Lemma 2.12/2.13, Cor 2.15) and Néron's torsion
descent (via Lang–Néron) over finitely generated fields. -/
theorem preservesPrincipal_of_homeomorph (X Y : Scheme.{u}) (K L : Type u)
    [Field K] [Field L] [CharZero K] [CharZero L] [IrreducibleSpace X] [IrreducibleSpace Y]
    (norm_X : IsNormalScheme X) (f : X ⟶ Spec (.of K)) (proj_f : IsProjectiveHom f)
    (norm_Y : IsNormalScheme Y) (g : Y ⟶ Spec (.of L)) (proj_g : IsProjectiveHom g)
    (h : 4 ≤ topologicalKrullDim X ∨
      (3 ≤ topologicalKrullDim X ∧ Algebra.EssFiniteType ℚ K ∧ Algebra.EssFiniteType ℚ L) ∨
      (2 ≤ topologicalKrullDim X ∧ Uncountable K ∧ Uncountable L))
    (φ : X ≃ₜ Y) [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] : PreservesPrincipal φ := by
  obtain ⟨k', _, _, f', hfin, hX⟩ := exists_npVar X K norm_X f proj_f
  obtain ⟨l', _, _, g', hfin', hY⟩ := exists_npVar Y L norm_Y g proj_g
  haveI := hX.isProper
  haveI := hY.isProper
  haveI := hX.charZero
  haveI := hY.charZero
  obtain ⟨n, hn⟩ := hX.exists_dim
  -- the dimension `n = d + 1` with `d ≥ 1`
  have hn2 : 2 ≤ n := by
    have h2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
      rcases h with h | h | h
      · exact le_trans (by norm_num) h
      · exact le_trans (by norm_num) h.1
      · exact h.1
    rw [hn] at h2
    exact_mod_cast h2
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd1 : 1 ≤ d := by omega
  rcases h with h | ⟨h, hK, hL⟩ | ⟨-, hK, hL⟩
  · -- `dim X ≥ 4`, `r = 2`
    have hd : 2 + 1 ≤ d := by
      rw [hn] at h
      have : (4 : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := h
      have : 4 ≤ d + 1 := by exact_mod_cast this
      omega
    obtain ⟨LX, _, LY, _, hLX, hLY, hφ⟩ :=
      exists_degreeCompatible_of_admissible hX hY 2 (Or.inl rfl) d hd hn φ
    exact preservesPrincipal_of_degreeCompatible hX hY d hd1 hn φ LX hLX LY hLY hφ
  · -- `dim X ≥ 3`, fields finitely generated over `ℚ`, `r = 1`
    have hd : 1 + 1 ≤ d := by
      rw [hn] at h
      have : (3 : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := h
      have : 3 ≤ d + 1 := by exact_mod_cast this
      omega
    have hk : IsHilbertian k' :=
      isHilbertian_of_essFiniteType k' (essFiniteType_of_finite (K := K) hK)
    have hl : IsHilbertian l' :=
      isHilbertian_of_essFiniteType l' (essFiniteType_of_finite (K := L) hL)
    obtain ⟨LX, _, LY, _, hLX, hLY, hφ⟩ :=
      exists_degreeCompatible_of_admissible hX hY 1 (Or.inr ⟨rfl, hk, hl⟩) d hd hn φ
    exact preservesPrincipal_of_degreeCompatible hX hY d hd1 hn φ LX hLX LY hLY hφ
  · -- `dim X ≥ 2`, uncountable fields
    haveI : Uncountable k' := uncountable_of_finite (K := K)
    haveI : Uncountable l' := uncountable_of_finite (K := L)
    obtain ⟨LX, _, LY, _, hLX, hLY, hφ⟩ :=
      exists_degreeCompatible_of_uncountable hX hY d hd1 hn φ
    exact preservesPrincipal_of_degreeCompatible hX hY d hd1 hn φ LX hLX LY hLY hφ

end KLOS

end
