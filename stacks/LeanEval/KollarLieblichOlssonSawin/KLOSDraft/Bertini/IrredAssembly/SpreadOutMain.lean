module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.SpreadOut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.FibreLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.ParamDict
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineApproximationFibre
public import StacksFrontier.Topology.Constructible.NoetherianNeighbourhood
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

set_option maxSynthPendingDepth 3

/-!
# Spreading out: a dense set of irreducible members contains a dense open set (L1)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]
  (V : LinSys f L) [FiniteDimensional k V]

/-- The locus of points of the parameter space whose fibre of the universal family is
geometrically irreducible. -/
def goodLocus : Set (familyOf f V).parameterBase :=
  {y | GeometricallyIrreducible ((familyOf f V).universalFamily.fiberToSpecResidueField y)}

theorem mem_goodLocus_iff [IsAlgClosed k] (s : V) (pt : Spec (.of k)) :
    (familyOf f V).parameterPoint (K := k) (coords s) pt ∈ goodLocus f V ↔
      IsIrreducible (locus s) := by
  set D := familyOf f V
  obtain ⟨p, hsq⟩ := D.exists_isPullback_universalFamily k (coords s)
  set h := (D.specializedDivisor k (coords s)).subschemeι ≫ D.baseChangeToSpec k with hh
  have hloc := geometricallyIrreducibleFiberLocus_eq_preimage_of_isPullback D.universalFamily h p
    (D.parameterPoint (K := k) (coords s)) hsq
  have h1 : D.parameterPoint (K := k) (coords s) pt ∈ goodLocus f V ↔
      GeometricallyIrreducible (h.fiberToSpecResidueField pt) := by
    have : pt ∈ {y' | GeometricallyIrreducible (h.fiberToSpecResidueField y')} ↔
        pt ∈ (D.parameterPoint (K := k) (coords s)) ⁻¹' goodLocus f V := by rw [hloc]; exact Iff.rfl
    exact this.symm
  rw [h1, isIrreducible_locus_iff]
  have h2 : GeometricallyIrreducible h ↔ GeometricallyIrreducible (h.fiberToSpecResidueField pt) := by
    rw [GeometricallyIrreducible.iff_geometricallyIrreducible_fiber]
    exact ⟨fun H => H pt, fun H q => by rwa [Subsingleton.elim q pt]⟩
  rw [← h2]
  constructor
  · intro H
    exact (@GeometricallyIrreducible.irreducibleSpace_of_subsingleton _ _ h H _ _)
  · intro H
    exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ h


theorem universalFamily_finitePresentation [IsProper f] :
    FinitePresentation (familyOf f V).universalFamily := by
  have h1 : LocallyOfFiniteType (AffineSpace.map (familyOf f V).basisIndex f) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType)
      (AffineSpace.isPullback_map (n := (familyOf f V).basisIndex) f).flip inferInstance
  have h2 : QuasiCompact (AffineSpace.map (familyOf f V).basisIndex f) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (AffineSpace.isPullback_map (n := (familyOf f V).basisIndex) f).flip inferInstance
  have h3 : QuasiSeparated (AffineSpace.map (familyOf f V).basisIndex f) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated)
      (AffineSpace.isPullback_map (n := (familyOf f V).basisIndex) f).flip inferInstance
  haveI : IsLocallyNoetherian (familyOf f V).parameterBase :=
    LocallyOfFiniteType.isLocallyNoetherian
      (𝔸((familyOf f V).basisIndex; Spec (.of k)) ↘ Spec (.of k))
  unfold Stacks.Bertini.FamilyDivisors.universalFamily Stacks.Bertini.FamilyDivisors.parameterBaseMap
  haveI : LocallyOfFiniteType ((familyOf f V).universalDivisor.subschemeι ≫
      AffineSpace.map (familyOf f V).basisIndex (familyOf f V).toBase) := inferInstance
  haveI : LocallyOfFinitePresentation ((familyOf f V).universalDivisor.subschemeι ≫
      AffineSpace.map (familyOf f V).basisIndex (familyOf f V).toBase) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem isGeneral_irreducible_of_dense [IsAlgClosed k] [IsProper f]
    (hdense : ∀ G : MvPolynomial (Fin (Module.finrank k V)) k, G ≠ 0 →
      ∃ s : V, MvPolynomial.eval (coords s) G ≠ 0 ∧ IsIrreducible (locus s)) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (locus s)) := by
  set D := familyOf f V with hD
  have hfp := universalFamily_finitePresentation f V
  have hloc : Topology.IsLocallyConstructible (goodLocus f V) :=
    isLocallyConstructible_geometricallyIrreducible_fiber _ hfp
  haveI : IsNoetherian D.parameterBase := D.isNoetherian_parameterBase
  haveI : IrreducibleSpace D.parameterBase := D.irreducibleSpace_parameterBase
  have hc : Topology.IsConstructible (goodLocus f V) :=
    hloc.isConstructible_of_subset_of_isCompact (Set.subset_univ _) isCompact_univ
  obtain ⟨pt⟩ : Nonempty (Spec (.of k)) := inferInstance
  have hdens : Dense (goodLocus f V) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨P, hP0, hP⟩ := exists_poly_param_mem D ⟨U, hU⟩ hne
    obtain ⟨s, hs, hirr⟩ := hdense P hP0
    exact ⟨D.parameterPoint (K := k) (coords s) pt, hP (coords s) hs pt,
      (mem_goodLocus_iff f V s pt).mpr hirr⟩
  obtain ⟨U0, hU0, hne0, hsub⟩ := hc.exists_isOpen_nonempty_subset_of_dense hdens
  obtain ⟨F, hF0, hF⟩ := exists_poly_param_mem D ⟨U0, hU0⟩ hne0
  exact ⟨F, hF0, fun s hs => (mem_goodLocus_iff f V s pt).mp (hsub (hF (coords s) hs pt))⟩

end KLOS.Bertini

end
