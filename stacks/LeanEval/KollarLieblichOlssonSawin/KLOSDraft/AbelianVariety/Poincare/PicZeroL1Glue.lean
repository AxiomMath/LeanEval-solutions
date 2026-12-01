module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Defs
public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula
public import StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.CoverInduction

set_option maxSynthPendingDepth 3

/-!
# L1, step 1: vanishing of all cohomology glues along a finite open cover (Mayer–Vietoris)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Opposite
  TopologicalSpace

universe u

namespace KLOS.AV

/-- All cohomology `Hⁿ(U, F)` of the module `F` over the open `U` vanishes. -/
def CohVanishOn {P : Scheme.{u}} (F : P.Modules) (U : P.Opens) : Prop :=
  ∀ n : ℕ, IsZero (((SheafOfModules.evaluation P.ringCatSheaf (op U)).rightDerived n).obj F)

section Abelian

variable {T : Type u} [TopologicalSpace T]
  [HasSheafify (Opens.grothendieckTopology T) AddCommGrpCat.{u}]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})]

theorem H'_zero_iff (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) (W : Opens T) :
    IsZero (Sheaf.H' G 0 W) ↔
      Subsingleton (Stacks.Cohomology.Locality.freeYonedaSheaf (J := Opens.grothendieckTopology T) W ⟶ G) := by
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  show Subsingleton (Ext.{u} (Stacks.Cohomology.Locality.freeYonedaSheaf
    (J := Opens.grothendieckTopology T) W) G 0) ↔ _
  exact Equiv.subsingleton_congr (Ext.addEquiv₀ (X := Stacks.Cohomology.Locality.freeYonedaSheaf
    (J := Opens.grothendieckTopology T) W) (Y := G)).toEquiv

theorem H'_zero_sup (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) (U V : Opens T)
    (hU : IsZero (Sheaf.H' G 0 U)) (hV : IsZero (Sheaf.H' G 0 V)) :
    IsZero (Sheaf.H' G 0 (U ⊔ V)) := by
  set S := Opens.mayerVietorisSquare U V
  rw [H'_zero_iff] at hU hV ⊢
  refine ⟨fun α β => ?_⟩
  have := S.shortComplex_exact
  have hepi : Epi S.shortComplex.g := inferInstance
  refine (cancel_epi S.shortComplex.g).1 ?_
  apply biprod.hom_ext'
  · exact hU.elim _ _
  · exact hV.elim _ _

theorem isZero_H'_finsetSup (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) {ι : Type*}
    [DecidableEq ι] (J : Finset ι) :
    ∀ (U : ι → Opens T),
      (∀ s ⊆ J, s.Nonempty → ∀ p : ℕ, IsZero (Sheaf.H' G p (s.inf U))) →
      ∀ p : ℕ, IsZero (Sheaf.H' G p (J.sup U)) := by
  induction J using Finset.induction with
  | empty =>
      intro U _ p
      simpa using Stacks.Cohomology.UniformVanishing.isZero_sheafCohomology_bot G p
  | @insert a J ha ih =>
      intro U hτ p
      have hR : ∀ p, IsZero (Sheaf.H' G p (U a)) := fun p => by
        simpa using hτ {a} (by simp) ⟨a, by simp⟩ p
      have hsup : (insert a J).sup U = J.sup U ⊔ U a := by
        rw [Finset.sup_insert]; exact sup_comm _ _
      rcases J.eq_empty_or_nonempty with rfl | hJne
      · simpa [hsup] using hR p
      have hL : ∀ p, IsZero (Sheaf.H' G p (J.sup U)) :=
        ih U (fun s hs hsne => hτ s (hs.trans (Finset.subset_insert a J)) hsne)
      have hLR : ∀ q, IsZero (Sheaf.H' G q (J.sup U ⊓ U a)) := by
        rw [Finset.sup_inf_distrib_right]
        refine ih (fun i ↦ U i ⊓ U a) ?_
        intro s hs hsne pp
        have hinf : s.inf (fun i ↦ U i ⊓ U a) = (insert a s).inf U := by
          rw [Stacks.Cohomology.UniformVanishing.finsetInf_inf U (U a) hsne, Finset.inf_insert, inf_comm]
        rw [hinf]
        exact hτ (insert a s) (Finset.insert_subset_insert a hs |>.trans (by
          intro t ht; exact ht)) ⟨a, by simp⟩ pp
      rw [hsup]
      cases p with
      | zero => exact H'_zero_sup G _ _ (hL 0) (hR 0)
      | succ q =>
          exact Stacks.Cohomology.UniformVanishing.isZero_sheafCohomology_sup G (J.sup U) (U a) q
            (hL _) (hR _) (hLR q)

theorem H'_zero_iff_sections (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (W : Opens T) : IsZero (Sheaf.H' G 0 W) ↔ Subsingleton (G.obj.obj (op W)) := by
  rw [H'_zero_iff]
  exact Equiv.subsingleton_congr (((sheafificationAdjunction (Opens.grothendieckTopology T)
    AddCommGrpCat.{u}).homEquiv _ G).trans (Stacks.Cohomology.Locality.repEquiv W G.obj))

end Abelian

/-- Module-valued vanishing is vanishing of the sheaf cohomology of the underlying abelian sheaf. -/
theorem cohVanishOn_iff {P : Scheme.{u}}
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u})]
    (F : P.Modules) (U : P.Opens) :
    CohVanishOn F U ↔ ∀ p : ℕ, IsZero (Sheaf.H' F.toAbelianSheaf p U) := by
  have hpos : ∀ n : ℕ, IsZero (((SheafOfModules.evaluation P.ringCatSheaf (op U)).rightDerived
      (n + 1)).obj F) ↔ IsZero (Sheaf.H' F.toAbelianSheaf (n + 1) U) := fun n =>
    (Stacks.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup _ U (n + 1) F).trans
      (Iso.isZero_iff (hgroupIsoSheafCohomology F U n))
  have hzero : IsZero (((SheafOfModules.evaluation P.ringCatSheaf (op U)).rightDerived 0).obj F) ↔
      IsZero (Sheaf.H' F.toAbelianSheaf 0 U) := by
    rw [H'_zero_iff_sections, Iso.isZero_iff
      ((SheafOfModules.evaluation P.ringCatSheaf (op U)).rightDerivedZeroIsoSelf.app F),
      ModuleCat.isZero_iff_subsingleton]
    exact Iff.rfl
  refine ⟨fun h p => ?_, fun h n => ?_⟩
  · cases p with
    | zero => exact hzero.1 (h 0)
    | succ n => exact (hpos n).1 (h (n + 1))
  · cases n with
    | zero => exact hzero.2 (h 0)
    | succ n => exact (hpos n).2 (h (n + 1))

/-- **Mayer–Vietoris induction** (Tag 01XI): if all
cohomology of `F` vanishes on every nonempty finite intersection of members of a finite family of
opens, it vanishes on their union. -/
theorem cohVanishOn_sup {P : Scheme.{u}} (F : P.Modules) {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (U : ι → P.Opens)
    (h : ∀ s ⊆ J, s.Nonempty → CohVanishOn F (s.inf U)) : CohVanishOn F (J.sup U) := by
  classical
  haveI : HasExt.{u} (Sheaf (Opens.grothendieckTopology P) AddCommGrpCat.{u}) := inferInstance
  rw [cohVanishOn_iff]
  exact isZero_H'_finsetSup F.toAbelianSheaf J U fun s hs hsne => (cohVanishOn_iff _ _).1 (h s hs hsne)

/-- `H^n(P, F) = 0` for the whole space gives `cohomologyK` subsingleton. -/
theorem subsingleton_cohomologyK_of_cohVanishOn {k : Type u} [Field k] {P : Scheme.{u}}
    (f : P ⟶ Spec (.of k)) (F : P.Modules) (h : CohVanishOn F ⊤) (n : ℕ) :
    Subsingleton (Stacks.CechKunneth.cohomologyK f F n) := by
  have := ModuleCat.subsingleton_of_isZero (h n)
  exact this

end KLOS.AV

end
