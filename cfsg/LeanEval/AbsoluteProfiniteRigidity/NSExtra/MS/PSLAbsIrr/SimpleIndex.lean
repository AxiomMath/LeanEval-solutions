module

public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherTypePreserving
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherExtremalParabolics
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.MinIndex

/-!
# Subgroups of `PSL_n(K)` have a proper subgroup of index `≤ |K|^n`

A non-trivial subgroup `T` of `PSL_n(K)` acts non-trivially on the points of the projective
space, so the stabiliser of some point is a proper subgroup of `T` of index `≤ (q^n-1)/(q-1)`.
Combined with `le_index_of_isQuasirandom` this bounds the quasirandomness degree of `T`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Gowers / Nikolov–Pyber quasirandomness (see `MinIndex.lean`).
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag Module

variable {n : ℕ} {K : Type} [Field K] [Fintype K]

/-- The stabiliser of a line has index `≤ |K|^n` in `PSL_n(K)`. -/
theorem index_projStabilizer_le_card_pow (W : Submodule K (Fin n → K)) (hW : finrank K W = 1) :
    (projStabilizer W).index ≤ Fintype.card K ^ n := by
  have h := index_projStabilizer W
  rw [hW, gaussianCoeff_one, Nat.card_eq_fintype_card] at h
  have hq : (2 : ℚ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have hq1 : (1 : ℚ) ≤ (Fintype.card K : ℚ) - 1 := by linarith
  have h2 : (((projStabilizer W).index : ℕ) : ℚ) ≤ (Fintype.card K : ℚ) ^ n := by
    rw [h, div_le_iff₀ (by linarith)]
    have : (0 : ℚ) ≤ (Fintype.card K : ℚ) ^ n := by positivity
    nlinarith
  exact_mod_cast h2

/-- A non-trivial subgroup of `PSL_n(K)` has a proper subgroup of index `≤ |K|^n`
(a point stabiliser). -/
theorem exists_proper_index_le {T : Type} [Group T] [Nontrivial T]
    (φ : T →* projectiveSL n K) (hφ : Function.Injective φ) :
    ∃ H : Subgroup T, H ≠ ⊤ ∧ H.index ≤ Fintype.card K ^ n := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  have key : ∀ W : Submodule K (Fin n → K), finrank K W = 1 → φ t ∈ projStabilizer W := by
    intro W hW
    have hne : (projStabilizer W).comap φ = ⊤ := by
      by_contra hne
      have h1 := hcon _ hne
      rw [Subgroup.index_comap] at h1
      have hfin : (projStabilizer W).relIndex ⊤ ≠ 0 := by
        rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite
      have := Subgroup.relIndex_le_of_le_right (H := projStabilizer W) (K := φ.range) (L := ⊤)
        le_top hfin
      rw [Subgroup.relIndex_top_right] at this
      exact absurd (this.trans (index_projStabilizer_le_card_pow W hW)) (not_le.2 h1)
    have : t ∈ (projStabilizer W).comap φ := by rw [hne]; trivial
    exact this
  obtain ⟨g, hg⟩ := proj_surjective n K (φ t)
  have hsc : g ∈ scalars n K := by
    refine mem_scalars_of_forall_point fun L hL => ?_
    have := key L hL
    rw [← hg, ← Subgroup.mem_comap, comap_projStabilizer] at this
    exact this
  have h1 : φ t = 1 := by rw [← hg]; exact proj_eq_one_iff.2 hsc
  exact ht (hφ (h1.trans (map_one φ).symm))

end NikolovSegal.MS.APR
