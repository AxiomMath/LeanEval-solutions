module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Pencil
public import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

set_option maxSynthPendingDepth 3

/-!
# Affine charts of integral surfaces over a field

For a scheme `X` of finite type over a field `k` with `dim X = 2`, we compute in an affine chart `U`:
the dimension of `Γ(X, U)` equals `dim X`, the function field has transcendence degree `2`,
`Γ(X, U)` is Noetherian, every maximal ideal has height `2`, and the function field is finitely
generated over `k`.  These feed the Krull-dimension arguments in `Krull.lean` and `Main.lean`.

## Main results
* `KLOS.Bertini.Jouanolou.Chart.exists_chart` : a nonempty scheme has a nonempty affine open.
* `KLOS.Bertini.Jouanolou.Chart.ringKrullDim_chart`,
  `ringKrullDim_sections_eq_topologicalKrullDim` : `dim Γ(X, U) = dim X`.
* `KLOS.Bertini.Jouanolou.Chart.trdeg_functionField` : the function field has transcendence
  degree `2`.
* `KLOS.Bertini.Jouanolou.Chart.height_maximal_eq_two` : maximal ideals of `Γ(X, U)` have height 2.
* `KLOS.Bertini.Jouanolou.Chart.exists_finset_adjoin_eq_top` : the function field is finitely
  generated over `k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Jouanolou.Chart

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

section
variable [IsIntegral X] [LocallyOfFiniteType f] (U : X.Opens) [Nonempty U]

theorem isScalarTower_chart :
    letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra f U
    letI := KLOS.functionFieldAlgebra f
    IsScalarTower k Γ(X, U) X.functionField := by
  letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra f U
  letI := KLOS.functionFieldAlgebra f
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  show (X.presheaf.germ ⊤ (genericPoint X) trivial).hom (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) = _
  have hη : genericPoint X ∈ U := by
    obtain ⟨x, hx⟩ := ‹Nonempty U›
    exact ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open U.isOpen hx
  exact (X.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) (genericPoint X) hη
    (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))).symm

theorem ringKrullDim_chart (hU : IsAffineOpen U) :
    letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra f U
    letI := KLOS.functionFieldAlgebra f
    ringKrullDim Γ(X, U) = (Cardinal.toENat (Algebra.trdeg k X.functionField) : WithBot ℕ∞) := by
  letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra f U
  letI := KLOS.functionFieldAlgebra f
  haveI := isScalarTower_chart (f := f) U
  haveI := Stacks.Algebraization.CurveThroughPoints.finiteType_sections f hU
  haveI := AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U hU
  exact (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, u, u, 0} k Γ(X, U) X.functionField).1

theorem ringKrullDim_sections_eq_topologicalKrullDim (k : Type u) [Field k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hU : IsAffineOpen U) :
    ringKrullDim Γ(X, U) = topologicalKrullDim X := by
  rw [topologicalKrullDim_eq_of_isOpen k X f (U : Set X) U.isOpen (by
    obtain ⟨x, hx⟩ := ‹Nonempty U›; exact ⟨x, hx⟩)]
  have e := hU.isoSpec.hom.homeomorph
  have h := IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact h.symm

end

section
variable [IsIntegral X]

theorem exists_chart : ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  exact ⟨W, hW, ⟨⟨x, hxW⟩⟩⟩

theorem toENat_trdeg_functionField [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X = 2) :
    letI := KLOS.functionFieldAlgebra f
    (Cardinal.toENat (Algebra.trdeg k X.functionField) : WithBot ℕ∞) = 2 := by
  obtain ⟨U, hU, hne⟩ := exists_chart (X := X)
  letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra f U
  have h1 := ringKrullDim_chart (f := f) U hU
  have h2 := ringKrullDim_sections_eq_topologicalKrullDim U k f hU
  rw [← h1, h2, hdim]

theorem trdeg_functionField [LocallyOfFiniteType f]
    (hdim : topologicalKrullDim X = 2) :
    letI := KLOS.functionFieldAlgebra f
    Algebra.trdeg k X.functionField = 2 := by
  letI := KLOS.functionFieldAlgebra f
  have h := toENat_trdeg_functionField (f := f) hdim
  have h' : Cardinal.toENat (Algebra.trdeg k X.functionField) = 2 :=
    WithBot.coe_injective (h.trans rfl)
  exact Cardinal.toENat_eq_ofNat.mp h'

theorem isNoetherianRing_sections [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) :
    IsNoetherianRing Γ(X, U) := by
  letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra f U
  haveI := Stacks.Algebraization.CurveThroughPoints.finiteType_sections f hU
  exact Algebra.FiniteType.isNoetherianRing k Γ(X, U)

theorem height_maximal_eq_two [LocallyOfFiniteType f] (U : X.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (hdim : topologicalKrullDim X = 2) (m : Ideal Γ(X, U)) [m.IsMaximal] :
    m.height = 2 := by
  letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra f U
  letI := KLOS.functionFieldAlgebra f
  haveI := isScalarTower_chart (f := f) U
  haveI := Stacks.Algebraization.CurveThroughPoints.finiteType_sections f hU
  haveI := AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U hU
  have h1 := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u, u, u, u} k Γ(X, U)
    X.functionField).2 m (Localization.AtPrime m)
  have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
  have h3 := toENat_trdeg_functionField (f := f) hdim
  rw [h2] at h1
  rw [← h1] at h3
  exact WithBot.coe_injective (h3.trans rfl)

theorem exists_finset_adjoin_eq_top [LocallyOfFiniteType f] :
    letI := KLOS.functionFieldAlgebra f
    ∃ S : Finset X.functionField, IntermediateField.adjoin k (S : Set X.functionField) = ⊤ := by
  classical
  obtain ⟨U, hU, hne⟩ := exists_chart (X := X)
  letI := Stacks.Algebraization.CurveThroughPoints.sectionsAlgebra f U
  letI := KLOS.functionFieldAlgebra f
  haveI := isScalarTower_chart (f := f) U
  haveI := Stacks.Algebraization.CurveThroughPoints.finiteType_sections f hU
  haveI := AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := Γ(X, U))
  refine ⟨s.image (algebraMap Γ(X, U) X.functionField), ?_⟩
  have hA : ∀ a : Γ(X, U), algebraMap Γ(X, U) X.functionField a ∈
      IntermediateField.adjoin k ((s.image (algebraMap Γ(X, U) X.functionField) : Finset _) : Set X.functionField) := by
    set E := IntermediateField.adjoin k ((s.image (algebraMap Γ(X, U) X.functionField) : Finset _) : Set X.functionField)
    let B : Subalgebra k Γ(X, U) := E.toSubalgebra.comap (IsScalarTower.toAlgHom k Γ(X, U) X.functionField)
    have hB : Algebra.adjoin k (s : Set Γ(X, U)) ≤ B := by
      refine Algebra.adjoin_le fun a ha => ?_
      show algebraMap Γ(X, U) X.functionField a ∈ E
      exact IntermediateField.subset_adjoin k _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha)))
    intro a
    have : a ∈ B := hB (hs ▸ Algebra.mem_top)
    exact this
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) z
  exact div_mem (hA a) (hA b)

end

end KLOS.Bertini.Jouanolou.Chart
end
