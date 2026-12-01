module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.BirFibTrdeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.BirFibCodimOne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Proofs.BirFibEtale
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion

set_option maxSynthPendingDepth 3

/-!
# N2: generic étaleness gives birationality from single-point fibres (Brief 5)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2

variable {k : Type u} [Field k]

/-- A point of the preimage of an open with trivial residue field extension has trivial residue
field extension for the restricted morphism. -/
theorem BirFib.isIso_residueFieldMap_morphismRestrict {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens)
    (y : (f ⁻¹ᵁ U).toScheme) (h : IsIso (f.residueFieldMap ((f ⁻¹ᵁ U).ι y))) :
    IsIso ((f ∣_ U).residueFieldMap y) := by
  have h2 : IsIso (((f ⁻¹ᵁ U).ι ≫ f).residueFieldMap y) := by
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' h inferInstance
  rw [← morphismRestrict_ι, Scheme.residueFieldMap_comp] at h2
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (U.ι.residueFieldMap ((f ∣_ U) y)) _ inferInstance h2

theorem isBirational_of_single_fibres_proof [CharZero k] {V X : Scheme.{u}} (gV : V ⟶ Spec (.of k))
    (gX : X ⟶ Spec (.of k)) [IsIntegral V] [IsIntegral X] [LocallyOfFiniteType gV]
    [QuasiCompact gV] [LocallyOfFiniteType gX] [QuasiCompact gX] (χ : V ⟶ X)
    (hχ : χ ≫ gX = gV) [IsDominant χ] (hdim : topologicalKrullDim V = topologicalKrullDim X)
    (J : Set (CodimOne X)) (hJ : J.Infinite) (w : CodimOne X → V)
    (hfib : ∀ j ∈ J, χ ⁻¹' {j.1} = {w j})
    (hres : ∀ j ∈ J, IsIso (Scheme.Hom.residueFieldMap χ (w j))) : IsBirational χ := by
  have hgen := BirFib.eq_genericPoint_of_dim_eq gV gX χ hχ hdim
  obtain ⟨U, hUd, hUfin, hUet⟩ := BirFib.exists_dense_open_finite_etale gV gX χ hχ hgen
  obtain ⟨j, hjJ, hjU⟩ : ∃ j ∈ J, j.1 ∈ U := by
    by_contra hcon
    push Not at hcon
    exact hJ ((BirFib.finite_codimOne_not_mem_of_dense gX U hUd).subset fun j hj => hcon j hj)
  -- the fibre of `χ ∣_ U` over `j` is the single point `w j`, with isomorphic residue field
  have hwj : χ (w j) = j.1 := by
    have : w j ∈ χ ⁻¹' {j.1} := by rw [hfib j hjJ]; rfl
    exact this
  have hwU : w j ∈ χ ⁻¹ᵁ U := by
    show χ (w j) ∈ U
    rw [hwj]; exact hjU
  have key : ∃ U' : U.toScheme.Opens, (⟨j.1, hjU⟩ : U.toScheme) ∈ U' ∧
      IsIso ((χ ∣_ U) ∣_ U') := by
    haveI := hUfin
    haveI := hUet
    refine exists_open_restrict_isIso_of_finite_etale_fiber_eq_singleton (χ ∣_ U)
      ⟨j.1, hjU⟩ ⟨w j, hwU⟩ ?_ ?_
    · ext y
      have hy : ((χ ∣_ U) y).1 = χ y.1 := morphismRestrict_base_coe χ U y
      have h1 : (χ ∣_ U) y = ⟨j.1, hjU⟩ ↔ χ y.1 = j.1 := by
        rw [← hy]; exact Subtype.ext_iff
      have h2 : χ y.1 = j.1 ↔ y.1 = w j := by
        have := Set.ext_iff.mp (hfib j hjJ) y.1
        simpa using this
      refine (Set.mem_singleton_iff.trans (h1.trans h2)).trans ?_
      refine Iff.trans ?_ Set.mem_singleton_iff.symm
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · intro hxs
      haveI : IsIso ((χ ∣_ U).residueFieldMap ⟨w j, hwU⟩) :=
        BirFib.isIso_residueFieldMap_morphismRestrict χ U _ (hres j hjJ)
      letI := ((U.toScheme.residueFieldCongr hxs).inv ≫
        (χ ∣_ U).residueFieldMap ⟨w j, hwU⟩).hom.toAlgebra
      have hbij : Function.Bijective (algebraMap (U.toScheme.residueField ⟨j.1, hjU⟩)
          ((χ ⁻¹ᵁ U).toScheme.residueField ⟨w j, hwU⟩)) := by
        have hiso : IsIso ((U.toScheme.residueFieldCongr hxs).inv ≫
            (χ ∣_ U).residueFieldMap ⟨w j, hwU⟩) := inferInstance
        exact (ConcreteCategory.isIso_iff_bijective _).1 hiso
      refine ⟨⟨fun x => ?_⟩, fun x _ => ?_⟩
      · obtain ⟨a, rfl⟩ := hbij.2 x
        exact isIntegral_algebraMap
      · obtain ⟨a, rfl⟩ := hbij.2 x
        exact ⟨a, rfl⟩
  obtain ⟨U', hsU', hiso⟩ := key
  have hηX : genericPoint X ∈ U := (genericPoint_specializes j.1).mem_open U.2 hjU
  have hχη : χ (genericPoint V) = genericPoint X := genericPoint_eq_of_isDominant χ
  have hηV : genericPoint V ∈ χ ⁻¹ᵁ U := by
    show χ (genericPoint V) ∈ U
    rw [hχη]; exact hηX
  have hη' : (⟨genericPoint X, hηX⟩ : U.toScheme) ∈ U' := by
    have hsp : (⟨genericPoint X, hηX⟩ : U.toScheme) ⤳ ⟨j.1, hjU⟩ :=
      (Topology.IsInducing.subtypeVal.specializes_iff).1 (genericPoint_specializes j.1)
    exact hsp.mem_open U'.2 hsU'
  have hmem : (χ ∣_ U) ⟨genericPoint V, hηV⟩ ∈ U' := by
    have : (χ ∣_ U) ⟨genericPoint V, hηV⟩ = ⟨genericPoint X, hηX⟩ :=
      Subtype.ext ((morphismRestrict_base_coe χ U _).trans hχη)
    rw [this]; exact hη'
  let z : ((χ ∣_ U) ⁻¹ᵁ U').toScheme := ⟨⟨genericPoint V, hηV⟩, hmem⟩
  have hz : IsIso (((χ ∣_ U) ∣_ U').stalkMap z) := ((isIso_iff_isIso_stalkMap _).mp hiso).2 z
  have h2 : IsIso ((χ ∣_ U).stalkMap z.1) :=
    (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
      (morphismRestrictStalkMap (χ ∣_ U) U' z)).1 hz
  have h3 : IsIso (χ.stalkMap (genericPoint V)) :=
    (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
      (morphismRestrictStalkMap χ U ⟨genericPoint V, hηV⟩)).1 h2
  simp only [isBirational_iff, genericPoints_eq_singleton, Set.bijOn_singleton,
    Set.mem_singleton_iff, forall_eq]
  exact ⟨hχη, h3⟩

end KLOS.Chow.N2
