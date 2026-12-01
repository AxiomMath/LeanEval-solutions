module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.POmegaPlus.GaussOfFrame
public import LeanEval.Ore.Lie.POmegaPlus.Gauss
public import LeanEval.Ore.Lie.POmegaPlus.Rank1

/-!
# `PΩ⁺_{2n}(K)`, large fields

Ellers–Gordeev with a regular split torus element, using the Gauss decomposition of
`POmegaPlus.Gauss`/`GaussOfFrame` and the rank-one case `POmegaPlus.Rank1`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open in
/-- Ore for `PΩ⁺_{2n}(K)`, large field: Ellers–Gordeev with a regular split torus element. -/
theorem ore_POmegaPlus_LargeField (n : ℕ) (K : Type) [Field K] [Finite K] (hq : 2 * n + 1 ≤ Nat.card K)
    [Finite (StatedProj (StatedOmega (StatedQuadPlus n K)))] [IsSimpleGroup (StatedProj (StatedOmega (StatedQuadPlus n K)))] (hnc : ¬ IsMulCommutative (StatedProj (StatedOmega (StatedQuadPlus n K)))) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadPlus n K))) = Set.univ := by
  have hn : 2 ≤ n := by
    by_contra hlt
    apply hnc
    have hc := omega_comm_of_lt_two (K := K) n (by omega)
    refine ⟨⟨fun a b => ?_⟩⟩
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    exact Subtype.ext (hc x.1 x.2 y.1 y.2)
  obtain ⟨h, hh, regU, regV⟩ := omegaPlus_regular n hn K hq
  set Q := StatedQuadPlus n K
  refine commutatorSet_quot_of_gauss (StatedOmega Q) (StatedScalars (Fin n ⊕ Fin n) K)
    (isoGrp Q) ?_ (fun c hc x hx => conj_mem_statedOmega Q hc hx) (uSet n K) (vSet n K)
    (fun u hu => hu.1) (fun v hv => hv.1) h hh ?_ regU regV
  · intro z hz c
    have hz' : z ∈ Subgroup.center (GL (Fin n ⊕ Fin n) K) := by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact hz
    exact Subgroup.mem_center_iff.1 hz' c
  · intro g hg hgZ
    exact omegaPlus_gauss n hn K hq g hg hgZ

end CFSG.LeanEval.Ore
