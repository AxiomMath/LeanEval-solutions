module

public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.SerreCondition
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeRegular
public import StacksFrontier.AlgebraicGeometry.Properties.Serre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.LocalGeometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Geometry.Assembly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul.Geometry.Ample
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPullbackCorollaries
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.FibreDimension

set_option maxSynthPendingDepth 3

/-!
# Dimension theory and local algebra for the zero scheme of a good pair (KLOS 3.3.12 (1))

General statements about schemes (nothing about `SheafModel` here):

* `IsComponentIn A W` : `W` is an irreducible component of the subset `A` of a scheme.
* `dim_stalk_add` : `dim 𝒪_{Y,x} + dim closure{x} = dim Y` for `Y` integral of finite type over a
  field.
* `dim_component_cartier` : Krull's Hauptidealsatz for a Cartier divisor on an irreducible closed
  subset.
* `inter_ne_empty_of_isAmple` : an ample section has a zero on every positive-dimensional
  irreducible closed subset of a proper scheme over a field.
* `exists_maximal_point_of_component` : for each component `C` of `Z(g)` there is a point
  `x ∈ C ∩ Z(f)` that is a generic point of a component of `B = Z(f) ∩ Z(g)` and has
  `dim 𝒪_{Y,x} = 2`.
* `reduced_of_geometry` : (Serre `R₀ + S₁`) given that, `Z(g)` is reduced and `f` is a
  nonzerodivisor on `𝒪_{Z(g)}`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS

/-- `W` is an irreducible component of the subset `A` of a topological space: a maximal
irreducible subset of `A`. -/
def IsComponentIn {Y : Type*} [TopologicalSpace Y] (A W : Set Y) : Prop :=
  Maximal (fun T : Set Y => IsIrreducible T ∧ T ⊆ A) W

variable {Y : Scheme.{u}} {k : Type u} [Field k]

/-- Dimension formula `dim 𝒪_{Y,x} + dim closure {x} = dim Y` for an integral scheme (locally) of
finite type over a field. -/
theorem dim_stalk_add [IsIntegral Y] (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π] (x : Y) :
    ringKrullDim (Y.presheaf.stalk x) + topologicalKrullDim (closure {x} : Set Y) =
      topologicalKrullDim Y :=
  dim_stalk_add_aux π x

/-- Krull's principal ideal theorem for a Cartier divisor on an irreducible closed subset `C`
(of a scheme locally of finite type over a field) not contained in it: every component of
`C ∩ V(I)` has dimension `dim C - 1`. -/
theorem dim_component_cartier (π : Y ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (I : Y.IdealSheafData) (hI : Stacks.Divisors.IsEffectiveCartierDivisor I)
    (C : Set Y) (hC : IsIrreducible C) (hCc : IsClosed C) (hCI : ¬ C ⊆ (I.support : Set Y))
    (W : Set Y) (hW : IsComponentIn (C ∩ (I.support : Set Y)) W) :
    topologicalKrullDim W + 1 = topologicalKrullDim C :=
  dim_component_cartier_aux π I hI C hC hCc hCI W hW

/-- On a scheme proper over a field, a section of an ample invertible module has a zero on every
irreducible closed subset of positive dimension. -/
theorem inter_nonempty_of_isAmple (π : Y ⟶ Spec (.of k)) [IsProper π] (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    [Stacks.Ample.IsInvertibleModule Y M] (hM : Scheme.Modules.IsAmple Y M) (s : Γ(M, ⊤))
    (C : Set Y) (hC : IsIrreducible C) (hCc : IsClosed C) (hdim : 1 ≤ topologicalKrullDim C) :
    (C ∩ ((zeroScheme Y M s).support : Set Y)).Nonempty :=
  inter_nonempty_of_isAmple_aux π M hM s C hCc hdim

/-- The dimension-theoretic input of KLOS 3.3.12 (1): each component `C` of `Z(g)` contains a
point `x ∈ Z(f)` which is a generic point of a component of `B = Z(f) ∩ Z(g)` and at which `Y`
has local dimension `2`. -/
theorem exists_maximal_point_of_component [IsIntegral Y] (π : Y ⟶ Spec (.of k)) [IsProper π]
    (M : Y.Modules) [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M]
    [Stacks.Ample.IsInvertibleModule Y M] (hM : Scheme.Modules.IsAmple Y M) (sf sg : Γ(M, ⊤))
    (hf : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme Y M sf))
    (hg : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme Y M sg))
    (hdim : 2 ≤ topologicalKrullDim Y)
    (hB : ∀ W, IsComponentIn (((zeroScheme Y M sf).support : Set Y) ∩ (zeroScheme Y M sg).support) W →
      topologicalKrullDim W + 2 = topologicalKrullDim Y)
    (C : Set Y) (hC : IsComponentIn ((zeroScheme Y M sg).support : Set Y) C) :
    ∃ x ∈ C, x ∈ (zeroScheme Y M sf).support ∧
      IsComponentIn (((zeroScheme Y M sf).support : Set Y) ∩ (zeroScheme Y M sg).support)
        (closure {x}) ∧ ringKrullDim (Y.presheaf.stalk x) = 2 :=
  exists_maximal_point_aux π _ _ hf hg hdim hB
    (fun C hC hCc hCd ↦ inter_nonempty_of_isAmple π M hM sf C hC hCc hCd) C hC

/-- Serre's criterion `R₀ + S₁` and local algebra: given the dimension-theoretic input, if `V(I_f)
∩ V(I_g)` is reduced then `V(I_g)` is reduced and `I_f` is a nonzerodivisor on it. -/
theorem reduced_of_geometry [IsIntegral Y] [IsLocallyNoetherian Y] (hS2 : HasPropertySk Y 2)
    (If Ig : Y.IdealSheafData) (hf : Stacks.Divisors.IsEffectiveCartierDivisor If)
    (hg : Stacks.Divisors.IsEffectiveCartierDivisor Ig) (hB : IsReduced (If ⊔ Ig).subscheme)
    (hC : ∀ C, IsComponentIn (Ig.support : Set Y) C →
      ∃ x ∈ C, x ∈ If.support ∧
        IsComponentIn ((If.support : Set Y) ∩ Ig.support) (closure {x}) ∧
          ringKrullDim (Y.presheaf.stalk x) = 2) :
    IsReduced Ig.subscheme ∧
      Stacks.Divisors.IsEffectiveCartierDivisor (If.comap Ig.subschemeι) := by
  haveI : IsLocallyNoetherian Ig.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian Ig.subschemeι
  have key := fun z hz => isField_stalk_and_notMem_of_isMax If Ig hf hg hB hC z hz
  have hred : IsReduced Ig.subscheme := by
    rw [isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero]
    refine ⟨isEffectiveCartierDivisor_hasPropertySk Ig hg 2 (by norm_num) hS2, fun z hz => ?_⟩
    have hmax : IsMax z := by
      rw [ringKrullDim_stalk_eq_coheight] at hz
      exact Order.coheight_eq_zero.1 (nonpos_iff_eq_zero.1 (by exact_mod_cast hz))
    exact isRegularLocalRing_of_isField (key z hmax).1
  haveI := hred
  refine ⟨hred, Stacks.Divisors.isPullbackDefined_of_isReduced Ig.subschemeι If hf
    fun ξ hξ => ?_⟩
  rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
  exact (key ξ (Stacks.Chow.isMax_of_mem_genericPoints ⟨ξ, hξ⟩)).2

end KLOS

end
