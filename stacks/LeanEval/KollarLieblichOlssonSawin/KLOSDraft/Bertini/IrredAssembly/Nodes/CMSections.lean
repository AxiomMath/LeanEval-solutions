module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMDefs
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.SectionSelection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction.VanishAt
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniCutStep

set_option maxSynthPendingDepth 3

/-!
# Pulling back sections to a component (book 10.1.15)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.CM

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {K : Type u} [Field K] [Algebra k K] {L : X.Modules} [IsInvertibleModule X L]

/-- The restriction `L' = (C_red ⟶ X)^* L` of `L` to a component. -/
abbrev compModule (C : Set (XK f K)) (hC : IsClosed C) (L : X.Modules) : (compSub C hC).Modules :=
  (Scheme.Modules.pullback (compToX C hC)).obj L

instance (C : Set (XK f K)) (hC : IsClosed C) : IsInvertibleModule (compSub C hC) (compModule C hC L) := by
  infer_instance

/-- Pullback of global sections to the component, as a map of the underlying types. -/
def cmap (C : Set (XK f K)) (hC : IsClosed C) (L : X.Modules)
    (s : Stacks.Bertini.globalSections k f L) :
    Stacks.Bertini.globalSections K (compHom C hC) (compModule C hC L) :=
  AlgebraicGeometry.pullbackGlobalSections (compToX C hC) L s

theorem cmap_add (C : Set (XK f K)) (hC : IsClosed C) (s t : Stacks.Bertini.globalSections k f L) :
    cmap C hC L (s + t) = cmap C hC L s + cmap C hC L t :=
  map_add (ConcreteCategory.hom (AlgebraicGeometry.pullbackGlobalSections (compToX C hC) L)) s t

/-- `a ∈ k` acts on the sections of the component through `k → K`. -/
theorem cmap_smul (C : Set (XK f K)) (hC : IsClosed C) (a : k)
    (s : Stacks.Bertini.globalSections k f L) :
    cmap C hC L (a • s) = algebraMap k K a • cmap C hC L s := by
  refine (AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul (compToX C hC) L _ s).trans ?_
  congr 1
  have happ : (compToX C hC).appLE (⊤ : X.Opens) (⊤ : (compSub C hC).Opens) (by simp) =
      (compToX C hC).appTop := Scheme.Hom.appLE_eq_app _
  have cond : compToX C hC ≫ f = compHom C hC ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    simp only [compToX, compHom, Category.assoc]
    rw [pullback.condition]
  have key : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop ≫ (compToX C hC).appTop =
      CommRingCat.ofHom (algebraMap k K) ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
        (compHom C hC).appTop := by
    rw [← Scheme.Hom.comp_appTop, cond, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  have h := congrArg (fun g => g.hom a) key
  exact h

attribute [local instance] Stacks.SectionsVanishingOnSubscheme.isInvertible_of_isInvertibleModule in
theorem finiteDimensional_comp_sections [IsProper f] (C : Set (XK f K)) (hC : IsClosed C) :
    FiniteDimensional K (Stacks.Bertini.globalSections K (compHom C hC) (compModule C hC L)) := by
  have : IsLocallyNoetherian (compSub C hC) := LocallyOfFiniteType.isLocallyNoetherian (compHom C hC)
  have : (compModule C hC L).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible _ _
  have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := K)
    (f := compHom C hC) (compModule C hC L)
  exact LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv K (compHom C hC) _).symm

/-- The zero locus of the pullback of a section is the preimage of its zero locus. -/
theorem zeroLocus_cmap (C : Set (XK f K)) (hC : IsClosed C)
    (s : Stacks.Bertini.globalSections k f L) :
    zeroLocus (compModule C hC L)
      (cmap C hC L s : Γ(compModule C hC L, ⊤)) =
      (compToX C hC).base ⁻¹' zeroLocus L (s : Γ(L, ⊤)) := by
  ext x
  refine (KLOS.Bertini.Red.mem_zeroLocus_iff_notMem _ x).trans ?_
  refine Iff.trans ?_ (KLOS.Bertini.Red.mem_zeroLocus_iff_notMem (L := L) (s : Γ(L, ⊤))
    ((compToX C hC).base x)).symm
  have := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    (compToX C hC) L (s : Γ(L, ⊤))
  have h2 : x ∈ (compToX C hC).base ⁻¹' Stacks.Ample.nonvanishingLocus L (s : Γ(L, ⊤)) ↔
      x ∈ Stacks.Ample.nonvanishingLocus (compModule C hC L) (cmap C hC L s : Γ(compModule C hC L, ⊤)) := by
    rw [this]; rfl
  exact not_congr h2.symm

end KLOS.Bertini.CM

end
