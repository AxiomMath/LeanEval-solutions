module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TupleIrredStep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.GeomIrred.MixedInduction
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

set_option maxSynthPendingDepth 3

/-!
# Iterated Bertini irreducibility over an algebraically closed field (helper for `TupleIrred`)

For `Y` an integral proper scheme over an algebraically closed field `K` of characteristic `0`,
`M` ample, `W ⊆ Γ(Y, M)` base point free, and `c + 1 ≤ dim Y`: a general `c`-tuple of `W` cuts `Y`
in an irreducible set.  This is `Mixed.isGeneral_goodD` (induction on `c` with Fubini and
spreading out) fed with the one step `isGeneral_inter_irreducible`; over `K = K̄` geometric
irreducibility is plain irreducibility.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji.TupleIrred

variable {K : Type u} [Field K]

/-- Over an algebraically closed field, an ideal sheaf with irreducible support is geometrically
irreducible. -/
theorem GI_of_isIrreducible [IsAlgClosed K] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of K))
    (J : Y.IdealSheafData) (h : IsIrreducible (J.support : Set Y)) : Tuple.GI g J := by
  haveI : IrreducibleSpace J.subscheme :=
    Stacks.Chow.irreducibleSpace_subscheme_of_isIrreducible J h
  exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed K _ _

/-- **Iterated Bertini irreducibility over `K̄`**. -/
theorem isGeneral_irreducible_tuple_algClosed [IsAlgClosed K] [CharZero K] {Y : Scheme.{u}}
    {g : Y ⟶ Spec (.of K)} [IsIntegral Y] [IsProper g] {M : Y.Modules} [IsInvertibleModule Y M]
    (hM : Scheme.Modules.IsAmple Y M) (W : KLOS.Bertini.LinSys g M) [FiniteDimensional K W]
    (hW : IsBaseFree W) (c : ℕ) (hc : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Y) :
    IsGeneral (k := K) (V := Fin c → W) (fun τ => IsIrreducible (⋂ i, locus (τ i) : Set Y)) := by
  haveI : Infinite K := CharZero.infinite K
  haveI : GeometricallyIrreducible g := by
    haveI : IrreducibleSpace Y := inferInstance
    exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed K _ _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, topologicalKrullDim Y = n := by
    have hlt := topologicalKrullDim_lt_top_of_isIntegral K g (𝟙 Y)
    generalize topologicalKrullDim Y = d at hc hlt ⊢
    induction d using WithBot.recBotCoe with
    | bot => exact absurd hc (by simp)
    | coe a =>
      induction a using ENat.recTopCoe with
      | top => exact absurd hlt (by simp)
      | coe m => exact ⟨m, rfl⟩
  have hcn : c < n := by
    rw [hn] at hc
    exact_mod_cast hc
  have key := KLOS.Lsim.Dense.GeomIrred.Mixed.isGeneral_goodD (f := g) hn c (fun _ => M)
    (fun _ => hM) (fun _ => W) ?_ hcn
  · refine key.mono fun t ht => ?_
    have := ht.1.isIrreducible
    rwa [KLOS.Lsim.Dense.GeomIrred.Mixed.support_tupleIdealD] at this
  · intro i D hD hdim
    have h1 := isGeneral_inter_irreducible hM W hW (D.support : Set Y)
      ⟨D.support.isClosed, hD.isIrreducible, hdim⟩
    refine h1.mono fun y ⟨hirr, hns⟩ => ⟨?_, hns⟩
    refine GI_of_isIrreducible g _ ?_
    rw [Scheme.IdealSheafData.support_sup]
    exact hirr

end KLOS.Ji.TupleIrred

end
