module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Split
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Count
public import StacksFrontier.AlgebraicGeometry.ResidueFieldClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegreeFormula
public import StacksFrontier.AlgebraicGeometry.Cohomology.ZeroDimensionalSupport.Vanishing
public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic

set_option maxSynthPendingDepth 3

/-!
# Leaf B: `deg_L` of a closed point is its residue degree
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.RDG

theorem fieldToResidue_comp_closedImmersion {k : Type u} [Field k] {Z X : Scheme.{u}}
    (i : Z ⟶ X) (f : X ⟶ Spec (.of k)) (z : Z) :
    fieldToResidue (i ≫ f) z = fieldToResidue f (i z) ≫ i.residueFieldMap z := by
  have h : X.presheaf.germ ⊤ (i z) trivial ≫ i.stalkMap z = i.appTop ≫ Z.presheaf.germ ⊤ z trivial :=
    i.germ_stalkMap ⊤ z trivial
  unfold fieldToResidue fieldToStalk
  simp only [Category.assoc, Scheme.Hom.comp_appTop]
  have h2 : X.residue (i z) ≫ i.residueFieldMap z = i.stalkMap z ≫ Z.residue z :=
    Scheme.residue_residueFieldMap i z
  refine congrArg (fun t => (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop f ≫ t) ?_
  rw [h2, ← Category.assoc, ← Category.assoc, h]

/-- (B') -/
theorem residueDegree_comp_closedImmersion {k : Type u} [Field k] {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (f : X ⟶ Spec (.of k)) (z : Z) :
    Stacks.EtaleCohomology.residueDegree (i ≫ f) z =
      Stacks.EtaleCohomology.residueDegree f (i z) := by
  haveI := residueFieldMap_isIso_of_isClosedImmersion i z
  unfold Stacks.EtaleCohomology.residueDegree
  letI : Algebra k (X.residueField (i z)) := (fieldToResidue f (i z)).hom.toAlgebra
  letI : Algebra k (Z.residueField z) := (fieldToResidue (i ≫ f) z).hom.toAlgebra
  have hc := fieldToResidue_comp_closedImmersion i f z
  let e : X.residueField (i z) ≃ₗ[k] Z.residueField z :=
    { (asIso (i.residueFieldMap z)).commRingCatIsoToRingEquiv.toAddEquiv with
      map_smul' := fun c x => by
        have := congrArg (fun g => g.hom c) hc
        simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
        show (i.residueFieldMap z).hom (((fieldToResidue f (i z)).hom c) * x) = _
        rw [map_mul, ← this]
        rfl }
  exact (e.finrank_eq).symm

/-- (B) `deg_L` of a closed point `x` is `[κ(x) : k]`. -/
theorem cycleDegree_closedPoint {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (x : X)
    (hx : IsClosed ({x} : Set X)) :
    cycleDegree k f L x = (Stacks.EtaleCohomology.residueDegree f x : ℤ) := by
  have hh : height x = 0 := by
    rw [Order.height_eq_zero]
    intro y hy
    have h1 : x ⤳ y := hy
    have h2 : y ∈ closure {x} := h1.mem_closure
    rw [hx.closure_eq] at h2
    exact le_of_eq (Set.mem_singleton_iff.mp h2).symm
  set I := Stacks.Chow.integralComponentAt x with hI
  haveI : IsIntegral I.subscheme := Stacks.Chow.isIntegral_integralComponentAt x
  have hrange : Set.range I.subschemeι = {x} := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    have := Stacks.Chow.coe_support_integralComponentAt x
    rw [hx.closure_eq] at this
    exact this
  haveI : Subsingleton I.subscheme := ⟨fun a b => by
    have ha : I.subschemeι a = x := Set.mem_singleton_iff.mp (hrange ▸ Set.mem_range_self a)
    have hb : I.subschemeι b = x := Set.mem_singleton_iff.mp (hrange ▸ Set.mem_range_self b)
    exact I.subschemeι.injective (ha.trans hb.symm)⟩
  haveI : DiscreteTopology I.subscheme := inferInstance
  have hdim : topologicalKrullDim I.subscheme ≤ 0 := topologicalKrullDim_zero_of_discreteTopology _
  have hd0 : (height x).toNat = 0 := by rw [hh]; rfl
  have key : ∀ (d : ℕ) (_ : d = 0) (hd : topologicalKrullDim I.subscheme ≤ d),
      intersectionNumber k f I.subschemeι d hd (fun _ => L) =
        (Stacks.EtaleCohomology.residueDegree f x : ℤ) := by
    intro d hd0 hd
    subst hd0
    rw [intersectionNumber_zero]
    obtain ⟨z, hz⟩ : ∃ z, I.subschemeι z = x := by
      have : x ∈ Set.range I.subschemeι := hrange ▸ Set.mem_singleton x
      exact this
    haveI : (SheafOfModules.unit I.subscheme.ringCatSheaf).IsCoherent :=
      Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (I.subschemeι ≫ f)
    have hsupp : topologicalKrullDim (SheafOfModules.supp
        (SheafOfModules.unit I.subscheme.ringCatSheaf)) ≤ 0 :=
      (topologicalKrullDim_subspace_le _ _).trans hdim
    have e1 := eulerCharacteristic_eq_finrank_cohomologyOverField_zero_of_supp_le_zero k
      (I.subschemeι ≫ f) (SheafOfModules.unit I.subscheme.ringCatSheaf) hsupp
    have e2 := finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k
      (I.subschemeι ≫ f)
    have e3 := Stacks.Chow.residueDegree_eq_finrank_globalSections k (I.subschemeι ≫ f) z
    have e4 := Stacks.Chow.residueDegree_eq_finrank_residueField k (I.subschemeι ≫ f) z
    have e5 := residueDegree_comp_closedImmersion I.subschemeι f z
    rw [hz] at e5
    have e6 : (I.subschemeι ≫ f).residueDegree z =
        Stacks.EtaleCohomology.residueDegree (I.subschemeι ≫ f) z := e4
    rw [← e5, ← e6, e3, e1]
    exact_mod_cast e2
  unfold cycleDegree
  rw [dif_pos (by rw [hd0]; exact_mod_cast hdim)]
  exact key _ hd0 _

end KLOS.Lift6410.RDG

end
