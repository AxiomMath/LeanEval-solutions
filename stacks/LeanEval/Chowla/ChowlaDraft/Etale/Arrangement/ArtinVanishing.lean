module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ExtensionByZeroEqPushforward
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.GenPosConcentration
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparablyClosed
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleCohomologyIntComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionCoefficientsDirectSums

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Artin vanishing for the complement of a general-position arrangement

`H^j(U, L) = 0` for `j > t` (Stacks 0F0V), `U ⊂ ℙ^t` affine of dimension `≤ t` over an
algebraically closed field `K`, and `L` any sheaf of `ℤ/ℓ`-modules.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

namespace GenPosArrangement

attribute [local instance] HasDerivedCategory.standard

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r) (ℓ : ℕ)

/-- `U` is open in `ℙ^t`, hence of topological Krull dimension `≤ t`. -/
theorem topologicalKrullDim_U_le : topologicalKrullDim A.U ≤ t := by
  have h := Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin K (r := t + 1) (Nat.succ_pos t)
  have h2 : topologicalKrullDim A.U ≤ topologicalKrullDim (Arrangement.ProjSpace K t) :=
    (Topology.IsOpenEmbedding.isInducing (A.opens.isOpenEmbedding)).topologicalKrullDim_le
  simpa [h] using h2.trans h.le

variable {A ℓ}
variable [Fact ℓ.Prime] [IsAlgClosed K]

/-- **Step 3** (Artin vanishing, Stacks 0F0V,
`Scheme.etaleCohomologicalDimension_le_add_of_topologicalKrullDim_le`; `U` is affine of
dimension `t`, `K` algebraically closed): `H^j(U, L) = 0` for `j > t`, any `L`. -/
theorem isZero_H_of_gt (L : EtaleModules.{u, 0} (ZMod ℓ) A.U) (j : ℤ) (hj : (t : ℤ) < j) :
    IsZero (A.cohomology ℓ L j) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
  have hcd : Scheme.etaleCohomologicalDimension A.U ≤ t := by
    have h := Scheme.etaleCohomologicalDimension_le_add_of_topologicalKrullDim_le K A.U A.toSpec t
      (A.topologicalKrullDim_U_le)
    have h0 : Scheme.etaleCohomologicalDimension (Spec (.of K)) ≤ 0 :=
      Scheme.etaleCohomologicalDimension_spec_le_zero_of_isSepClosed K
    simpa using h.trans (add_le_add_right h0 _)
  refine isZero_rightDerivedPlus_of_subsingleton_sheafH A.U L n ?_
  refine (Scheme.etaleCohomologicalDimension_le_iff A.U t).1 hcd _ ?_ n (by exact_mod_cast (by omega : t < n))
  intro V x
  exact ⟨⊤, A.U.smallEtaleTopology.top_mem V, fun W g _ => ⟨ℓ, (Fact.out : ℓ.Prime).pos, by
    show ℓ • ((L.obj.map g.op).hom x : L.obj.obj (Opposite.op W)) = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]⟩⟩

end GenPosArrangement

end ChowlaDraft
