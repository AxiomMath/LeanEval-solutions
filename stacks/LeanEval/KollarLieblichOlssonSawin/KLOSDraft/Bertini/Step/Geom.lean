module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Descent

set_option maxSynthPendingDepth 3

/-!
# Bertini irreducibility over `k̄` for a geometrically irreducible variety

If `Y` is an integral proper `k`-scheme with `Y_k̄` irreducible and `V` a mobile linear system of
image dimension `≥ 2`, then for a general member `s` the base change to `k̄` of `Z(s)` is irreducible.
(This is the proof of `bertini_irreducible` (book 10.1.15) with the single component `C = Y_k̄`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Step

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))
  {M : Y.Modules} [IsInvertibleModule Y M]

theorem isGeneral_geometrically_irreducible_locus [CharZero k] [IsIntegral Y] [IsProper g]
    (V : LinSys g M) [FiniteDimensional k V] (hV : IsMobile V) (hdim : ImageDimGE 2 V)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (hK : IrreducibleSpace (baseChange g K)) :
    IsGeneral (k := k) (V := V)
      (fun s => IsIrreducible ((baseChangeProj g K) ⁻¹' locus s)) := by
  classical
  haveI : IsAlgClosed K := IsAlgClosure.isAlgClosed k (K := K)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hC : (Set.univ : Set (baseChange g K)) ∈ irreducibleComponents (baseChange g K) := by
    rw [irreducibleComponents_eq_singleton]; rfl
  obtain ⟨Y', g', hY', hg', ι, hι, L', hL', W, hW, c, hrange, hmob, hdimW, hadd, hsmul, hspan,
    hlocus⟩ := exists_component_model g V hV hdim K _ hC
  obtain ⟨FW, hFW0, hFW⟩ := bertini_irreducible_algClosed g' W hmob hdimW
  obtain ⟨F, hF0, hF⟩ := exists_poly_of_semilinear_span c hadd hsmul hspan FW hFW0
  refine ⟨F, hF0, fun s hs => ?_⟩
  have hirr : IsIrreducible (locus (c s)) := hFW (c s) (hF s hs)
  have key : Set.univ ∩ baseChangeProj g K ⁻¹' locus s = ι.base '' locus (c s) :=
    (hlocus s).symm
  rw [Set.univ_inter] at key
  show IsIrreducible (baseChangeProj g K ⁻¹' locus s)
  rw [key]
  exact hirr.image _ ι.base.hom.continuous.continuousOn

end KLOS.Bertini.Step

end
