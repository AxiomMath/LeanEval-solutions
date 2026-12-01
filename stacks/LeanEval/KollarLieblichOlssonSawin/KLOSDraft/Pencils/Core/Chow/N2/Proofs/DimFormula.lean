module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.FibrePointResidueField
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ResidueTrdeg

set_option maxSynthPendingDepth 3

/-!
# N2: the dimension formula for the generic fibre (Stacks 02JX / 0AFF)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2

variable {k : Type u} [Field k]

/-- Dimension of the closure of a point, as the residue transcendence degree of the structure
morphism. -/
theorem DimFormula.dim_closure_eq_resTrdeg {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] (y : Y) :
    topologicalKrullDim (closure {y} : Set Y) =
      ((Cardinal.toNat (Stacks.Chow.residueTrdeg g y) : ℕ) : WithBot ℕ∞) := by
  rw [Stacks.Chow.topologicalKrullDim_closure_singleton_eq k g y,
    Stacks.Chow.relativeDimension_apply_add_residueTrdeg,
    Stacks.Chow.fieldChowSituation_dimensionFunction_eq_zero, zero_add]
  simp

theorem DimFormula.resTrdeg_fiber {S R : Scheme.{u}} (p : S ⟶ R) (t : S) :
    Stacks.Chow.residueTrdeg (p.fiberToSpecResidueField (p.base t)) (p.asFiber t) =
      Stacks.Chow.residueTrdeg p t := by
  have h := Stacks.Chow.residueTrdeg_eq_of_comp_eq_comp (p.fiberι (p.base t)) p
    (p.fiberToSpecResidueField (p.base t)) (R.fromSpecResidueField (p.base t))
    (p.fiber_fac (p.base t)) (p.asFiber t)
  rw [Scheme.Hom.fiberι_asFiber] at h
  exact h.symm

theorem DimFormula.fibre_homeo {S R : Scheme.{u}} (p : S ⟶ R) (t : S) :
    topologicalKrullDim (closure {p.asFiber t} : Set (p.fiber (p.base t))) =
      topologicalKrullDim (closure {t} ∩ p.base ⁻¹' {p.base t} : Set S) := by
  have hemb := (p.fiberι (p.base t)).isEmbedding
  have h1 : closure {p.asFiber t} = (p.fiberι (p.base t)).base ⁻¹'
      closure {t} := by
    rw [hemb.closure_eq_preimage_closure_image, Set.image_singleton, Scheme.Hom.fiberι_asFiber]
  have h2 : (p.fiberι (p.base t)).base '' closure {p.asFiber t} =
      closure {t} ∩ p.base ⁻¹' {p.base t} := by
    rw [h1, Set.image_preimage_eq_inter_range, Scheme.Hom.range_fiberι, Set.inter_comm]
  exact ((hemb.homeomorphImage _).trans (Homeomorph.setCongr h2)).isHomeomorph.topologicalKrullDim_eq

theorem dim_formula_proof {S R : Scheme.{u}} (gS : S ⟶ Spec (.of k)) (gR : R ⟶ Spec (.of k))
    [LocallyOfFiniteType gS] [QuasiCompact gS] [LocallyOfFiniteType gR] [QuasiCompact gR]
    (p : S ⟶ R) (hp : p ≫ gR = gS) {T : Set S} (hT : IsIrreducible T) (hTc : IsClosed T) (ζ : R)
    (hζ : closure (p '' T) = closure {ζ}) :
    topologicalKrullDim T =
      topologicalKrullDim (closure {ζ} : Set R) + topologicalKrullDim (T ∩ p ⁻¹' {ζ} : Set S) := by
  subst hp
  haveI : LocallyOfFiniteType p := LocallyOfFiniteType.of_comp (f := p) (g := gR) inferInstance
  obtain ⟨t, ht⟩ := QuasiSober.sober hT hTc
  have hcl : closure {t} = T := ht.def
  have hζt : p.base t = ζ := by
    have h1 : closure {p.base t} = closure {ζ} := by
      rw [← hζ]
      apply le_antisymm
      · exact closure_mono (Set.singleton_subset_iff.2 ⟨t, hcl ▸ subset_closure rfl, rfl⟩)
      · refine closure_minimal ?_ isClosed_closure
        rintro _ ⟨x, hx, rfl⟩
        rw [← hcl] at hx
        exact map_mem_closure p.continuous hx (by simp)
    exact (inseparable_iff_closure_eq.2 h1).eq
  subst hζt
  rw [← hcl]
  have hF : LocallyOfFiniteType (p.fiberToSpecResidueField (p.base t)) := inferInstance
  have e1 := DimFormula.dim_closure_eq_resTrdeg (p ≫ gR) t
  have e2 := DimFormula.dim_closure_eq_resTrdeg gR (p.base t)
  have e3 := DimFormula.dim_closure_eq_resTrdeg (k := ↑(R.residueField (p.base t)))
    (p.fiberToSpecResidueField (p.base t)) (p.asFiber t)
  rw [DimFormula.resTrdeg_fiber] at e3
  rw [← DimFormula.fibre_homeo p t, e1, e2, e3, Stacks.Chow.residueTrdeg_comp,
    Cardinal.toNat_add (Stacks.Chow.residueTrdeg_lt_aleph0 gR _)
      (Stacks.Chow.residueTrdeg_lt_aleph0 p _)]
  push_cast
  rfl

end KLOS.Chow.N2
end
