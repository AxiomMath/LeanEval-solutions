module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.Leaves
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SectionDegree
public import StacksFrontier.AlgebraicGeometry.Curves.RiemannRochSection
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GenusUnion

set_option maxSynthPendingDepth 3

/-!
# Leaf (b): `h⁰(N) ≤ h⁰(𝒪_C) + max 0 (deg N)` on an integral proper curve
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Opposite

universe u

namespace KLOS.HI

attribute [local instance] AlgebraicGeometry.isInvertible_update

variable {k : Type u} [Field k]

/-- For an invertible module `N`, the evaluation isomorphism `N ⊗ N^∨ ≅ 𝒪_C` (tensor with the dual is the unit module). -/
def LeafB.tensorDual_iso {C : Scheme.{u}} (N : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] :
    Stacks.Duality.tensorModule N (Stacks.Duality.dualModule N) ≅ SheafOfModules.unit C.ringCatSheaf := by
  have e : (Stacks.Duality.dualModule N).tensorObj N ≅ SheafOfModules.unit C.ringCatSheaf :=
    haveI : Stacks.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
    have hi := Stacks.SheafOfModules.Invertible.isIso_evaluation C.presheaf C.ringCatSheaf.2 N
    @asIso _ _ _ _ _ hi
  exact Stacks.SheafOfModules.tensorSheafBraiding C.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf C) N _ ≪≫ e

theorem h0_le_of_integral_curve_proved {C : Scheme.{u}} (pC : C ⟶ Spec (.of k)) [IsProper pC]
    [IsIntegral C] (hd : topologicalKrullDim C ≤ 1) (N : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N] :
    (hh pC N 0 : ℤ) ≤ hh pC (SheafOfModules.unit C.ringCatSheaf) 0 +
      max 0 (intersectionNumber k pC (𝟙 C) 1 hd (fun _ => N)) := by
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian pC
  haveI : CompactSpace C := (quasiCompact_iff_compactSpace pC).mp inferInstance
  haveI : IsNoetherian C := {}
  by_cases h0 : hh pC N 0 = 0
  · rw [h0]
    have := le_max_left 0 (intersectionNumber k pC (𝟙 C) 1 hd (fun _ => N))
    push_cast
    omega
  have hpos : 0 < Module.finrank k (cohomologyOverField k pC N 0) := Nat.pos_of_ne_zero h0
  haveI : Nontrivial (cohomologyOverField k pC N 0) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨a, ha⟩ := exists_ne (0 : cohomologyOverField k pC N 0)
  let eN := (cohomologyOverFieldZeroLinearIso k pC N).hom
  let s : Γ(N, ⊤) := eN a
  have hs : s ≠ 0 := fun h => ha (by
    have h' : eN a = eN 0 := by rw [map_zero]; exact h
    exact (ConcreteCategory.injective_of_mono_of_preservesPullback eN) h')
  let t : N.sections := N.val.sectionsMk
    (fun U => N.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
      intro U V f
      show N.presheaf.map f (N.presheaf.map (homOfLE le_top).op s) =
        N.presheaf.map (homOfLE le_top).op s
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  have heval : t.eval (op ⊤) = s := by
    show N.presheaf.map (𝟙 (op ⊤)) s = s
    simp
  have hdeg : intersectionNumber k pC (𝟙 C) 1 hd (fun _ => N) =
      (hh (zeroι N s ≫ pC) ((Scheme.Modules.pullback (zeroι N s)).obj N) 0 : ℤ) := by
    rw [intersectionNumber_one_eq_invertibleCurveDegree k pC (𝟙 C) hd N,
      invertibleCurveDegree_comp_pullback_id k pC hd N,
      invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme k pC hd N t
        (by rw [heval]; exact hs) (forall_finiteDimensional_cohomologyOverField_unit k pC), heval]
    rfl
  have hreg : IsRegularSection C.sheaf.obj C.ringCatSheaf.property t :=
    isRegularSection_of_eval_top_ne_zero N t (by rw [heval]; exact hs)
  obtain ⟨hw, hSE⟩ := isShortExactUnitSequence_zeroScheme N t hreg
  have hNstacks : Stacks.SheafOfModules.IsInvertible C.sheaf.obj C.ringCatSheaf.property N :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ inferInstance
  have hNcoh : SheafOfModules.IsCoherent N :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible C N
  have hD : Stacks.Divisors.IsEffectiveCartierDivisor (zeroScheme C N (t.eval (op ⊤))) :=
    (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection C N t).mpr hreg
  have hfin : IsFinite ((zeroScheme C N (t.eval (op ⊤))).subschemeι ≫ pC) :=
    isFinite_divisorSubscheme k pC hd (zeroScheme C N (t.eval (op ⊤)))
  haveI : IsLocallyNoetherian (zeroScheme C N (t.eval (op ⊤))).subscheme :=
    isLocallyNoetherian_of_isFinite ((zeroScheme C N (t.eval (op ⊤))).subschemeι ≫ pC)
  have hpull : SheafOfModules.IsCoherent
      ((Scheme.Modules.pullback (zeroScheme C N (t.eval (op ⊤))).subschemeι).obj N) :=
    isCoherent_pullback (zeroScheme C N (t.eval (op ⊤))).subschemeι N
  haveI : IsProper ((zeroScheme C N (t.eval (op ⊤))).subschemeι ≫ pC) := inferInstance
  have hB0 := finiteDimensional_cohomologyOverField_of_isProper k pC N 0
  have hC0 := finiteDimensional_cohomologyOverField_pushforward_of_isClosedImmersion k
    (zeroScheme C N (t.eval (op ⊤))).subschemeι pC _ 0
    (finiteDimensional_cohomologyOverField_of_isProper k
      ((zeroScheme C N (t.eval (op ⊤))).subschemeι ≫ pC)
      ((Scheme.Modules.pullback (zeroScheme C N (t.eval (op ⊤))).subschemeι).obj N) 0)
  have hle := AlgebraicGeometry.finrank_cohomologyOverField_zero_le_of_shortExact (k := k) (f := pC) _ _ hw hSE hB0 hC0
  rw [← finrank_cohomologyOverField_pushforward_of_isClosedImmersion k
    (zeroScheme C N (t.eval (op ⊤))).subschemeι pC _ 0] at hle
  rw [heval] at hle
  have hiso : hh pC (SheafOfModules.unit C.ringCatSheaf) 0 =
      Module.finrank k (cohomologyOverField k pC (SheafOfModules.unit C.ringCatSheaf) 0) := rfl
  rw [hdeg]
  have := le_max_right 0 (hh (zeroι N s ≫ pC) ((Scheme.Modules.pullback (zeroι N s)).obj N) 0 : ℤ)
  have h2 : (hh pC N 0 : ℤ) ≤ hh pC (SheafOfModules.unit C.ringCatSheaf) 0 +
      hh (zeroι N s ≫ pC) ((Scheme.Modules.pullback (zeroι N s)).obj N) 0 := by exact_mod_cast hle
  omega

end KLOS.HI

end
