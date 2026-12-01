module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Irreducibility of the arrangement complement
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace ChowlaDraft
namespace GenPosArrangement

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r)

/-- `U` is irreducible (a nonempty open of projective space). -/
instance irreducibleSpace_U : IrreducibleSpace A.U := by
  have hint : IsIntegral (Arrangement.ProjSpace K t) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj K t
  have hne : Nonempty A.U := by
    have hm : Stacks.AlgebraicGeometry.ProjPolyChart.genericPoint K t ∈ A.opens := by
      rw [opens, opensOf, Proj.mem_basicOpen]
      intro hmem
      rw [show (Stacks.AlgebraicGeometry.ProjPolyChart.genericPoint K t).asHomogeneousIdeal = ⊥
        from rfl] at hmem
      exact (Finset.prod_ne_zero_iff.2 fun i _ => A.formPoly_ne_zero i)
        (Stacks.AlgebraicGeometry.ProjPolyChart.eq_zero_of_mem_bot K t hmem)
    exact ⟨⟨_, hm⟩⟩
  exact A.ι.isOpenEmbedding.irreducibleSpace

end GenPosArrangement
end ChowlaDraft
