module

public import LeanEval.Ore.Sporadic.BFive.Lift50
public import LeanEval.Ore.Sporadic.MLoc.L5B.RankCover
public import LeanEval.Ore.Sporadic.MLoc.Defs

/-!
# `C(t) → B` bridge for the 5B class

Defines `π5 : C(tGmat) →* B`, the composite of the quotient `C(t) → C(t)/⟨t⟩` with the corpus isomorphism `phiB : Cbar ≃* B` (Monster 2A-centraliser `2.B`), and records that it is surjective with kernel `⟨tC⟩`. Used to push 5-elements of `C(t)` to the Baby Monster. References: ATLAS, *Monster*, `2.B`; Wilson, *The Finite Simple Groups*, §5.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.LeanEval.Ore.BM CFSG.Monster.B

/-- the bridge `C(tGmat) → B` through the corpus isomorphism `phiB : Cbar ≃* B`
(`phiB xBar` is a `2B_B` involution, unlike the chosen `BM.πB`) -/
@[expose] noncomputable def π5 : ↥(cent tGmat) →* NativeSporadic.B :=
  (phiB : Cbar →* NativeSporadic.B).comp centToCbar

/-- `π5` is surjective. -/
theorem π5_surj : Function.Surjective π5 :=
  phiB.surjective.comp centToCbar_surjective

/-- The kernel of `π5` is `⟨tC⟩`, of order 2. -/
theorem π5_ker : π5.ker = Subgroup.zpowers tC := by
  have h : π5.ker = centToCbar.ker := by
    ext x
    simp [π5]
  rw [h]
  ext x
  rw [MonoidHom.mem_ker]
  change kappa (centEquivCgen x) = 1 ↔ _
  rw [← MonoidHom.mem_ker, ker_kappa, Zstar, ← centEquivCgen_self]
  simp only [Subgroup.mem_zpowers_iff, ← map_zpow, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- `xGmat` centralises `tGmat`. -/
theorem xGmat_mem_cent : xGmat ∈ cent tGmat := by
  have : xGmat.1 ∈ (cent tGmat).map Gmat.subtype := by
    rw [map_cent_tGmat]; exact xmat_mem_Cgen
  obtain ⟨c, hc, he⟩ := this
  have : c = xGmat := Subtype.ext he
  rwa [← this]

/-- `π5` sends `xGmat` to `phiB xBar`. -/
theorem π5_xG : π5 ⟨xGmat, xGmat_mem_cent⟩ = phiB xBar := rfl

end CFSG.LeanEval.Ore.M.L5B
