module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.CDCone
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.CDProj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.CDGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Dim

set_option maxSynthPendingDepth 3

/-!
# Dimension comparison between the cone and the projective variety

The key dimension statement for (CD): for homogeneous `J ≤ I`, `dim V(I B_J) ≥ c + 1` iff
`dim V₊(I) ≥ c` (for `V₊(I)` seen inside `V₊(J)`).  It is obtained from the cone and projective
sides (`CDCone`, `CDProj`) and the dimension formula `dim V₊(I) + 1 = dim S/I` (`Dim`).

## Main results
* `KLOS.Bertini.Hartshorne.PN.not_le_topologicalKrullDim_of_isEmpty` : the empty space has no
  dimension `≥ c`.
* `KLOS.Bertini.Hartshorne.PN.coneDim_iff_projDim` : `c + 1 ≤ dim V(I B_J) ↔ c ≤ dim V₊(I)`.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {N : ℕ}

theorem not_le_topologicalKrullDim_of_isEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X] (c : ℕ) :
    ¬ (c : WithBot ℕ∞) ≤ topologicalKrullDim X :=
  not_le_of_gt (topologicalKrullDim_empty_lt X c)

/-- The key dimension comparison: `dim V(I B_J) ≥ c + 1` iff `dim V₊(I) ≥ c`. -/
theorem coneDim_iff_projDim {J I : Ideal (S K N)} (hI : I.IsHomogeneous (grading K N))
    (hJI : J ≤ I) (c : ℕ) :
    ((c + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (coneRing K N I) ↔
      (c : WithBot ℕ∞) ≤ topologicalKrullDim (projZeroLocus K N I) := by
  by_cases hI1 : I = ⊤
  · subst hI1
    have h1 : IsEmpty (projZeroLocus K N (⊤ : Ideal (S K N))) :=
      ⟨fun x => x.1.isPrime.ne_top (top_le_iff.1 (mem_projZeroLocus_iff.1 x.2))⟩
    have h2 : Subsingleton (coneRing K N (⊤ : Ideal (S K N))) := by
      show Subsingleton (Shat K N ⧸ Ideal.map (toShat K N) ⊤)
      rw [Ideal.map_top]
      exact Ideal.Quotient.subsingleton_iff.2 rfl
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact iff_of_false (not_le_of_gt (WithBot.bot_lt_coe _)) (not_le_topologicalKrullDim_of_isEmpty c)
  · rw [coneRing_dim I hI hI1]
    by_cases hne : (projZeroLocus K N I).Nonempty
    · rw [← dim_projZeroLocus_add_one I hI hne]
      exact withBot_add_one_le_iff c _
    · have h1 : IsEmpty (projZeroLocus K N I) := Set.isEmpty_coe_sort.2 (Set.not_nonempty_iff_eq_empty.1 hne)
      refine iff_of_false ?_ (not_le_topologicalKrullDim_of_isEmpty c)
      have := ringKrullDim_le_zero_of_projZeroLocus_empty hI hne
      intro h
      have := h.trans this
      exact absurd this (not_le_of_gt (by exact_mod_cast Nat.succ_pos c))

end KLOS.Bertini.Hartshorne.PN

end
