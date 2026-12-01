module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.LeafDSeq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Bound.LeafDIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist
public import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorFirstDifference

set_option maxSynthPendingDepth 3

/-!
# Leaf (d): `h⁰(M) ≤ h⁰(M ⊗ P⁻¹) + h⁰(Z(s), M|_{Z(s)})`

Tensoring `0 → 𝒪 → P → ι_*ι^*P → 0` with the invertible `M ⊗ P⁻¹` gives
`0 → M ⊗ P⁻¹ → M → ι_*ι^*M → 0`, and `H⁰` is left exact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical MonoidalCategory
  Opposite

universe u

namespace KLOS.HI.D

attribute [local instance] AlgebraicGeometry.isInvertible_update schemeModulesMonoidal
  schemeModulesSymmetric

variable {k : Type u} [Field k] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}

theorem h0_le_add_restrict_proved [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (P : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P]
    (s : Γ(P, ⊤)) (hs : s ≠ 0) (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M] :
    hh g M 0 ≤ hh g (Stacks.Duality.tensorModule M (Stacks.Duality.dualModule P)) 0 +
      hh (zeroι P s ≫ g) ((Scheme.Modules.pullback (zeroι P s)).obj M) 0 := by
  have hst : (Stacks.Divisors.sectionsOfTop P s).eval (op ⊤) = s :=
    Stacks.Divisors.sectionsOfTop_eval_top P s
  obtain ⟨t, rfl⟩ : ∃ t : P.sections, t.eval (op ⊤) = s := ⟨_, hst⟩
  clear hst
  have hreg := isRegularSection_of_eval_top_ne_zero P t hs
  set M' := Stacks.Duality.tensorModule M (Stacks.Duality.dualModule P) with hM'
  obtain ⟨w, hS⟩ := shortExact_zeroScheme_twist_of_isRegularSection Y P t hreg M'
  set i := zeroι P (t.eval (op ⊤)) with hi
  set S := ShortComplex.mk _ _ w with hSdef
  have hcoh : ∀ (X : Scheme.{u}) (p : X ⟶ Spec (.of k)), IsProper p → ∀ (A : X.Modules),
      SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A →
      ∀ n, FiniteDimensional k (cohomologyOverField k p A n) := fun X p _ A _ n =>
    forall_finiteDimensional_cohomologyOverField_of_isProper k p A
      (SheafOfModules.isCoherent_of_isInvertible k p A) n
  have e : Stacks.Duality.tensorModule M' P ≅ M := asIso (Stacks.Duality.dualContraction M P)
  have h1 : FiniteDimensional k (cohomologyOverField k g S.X₁ 0) := hcoh Y g inferInstance M' inferInstance 0
  have hCinv : SheafOfModules.IsInvertible (zeroSub P (t.eval (op ⊤))).presheaf
      (zeroSub P (t.eval (op ⊤))).ringCatSheaf.2
      ((Scheme.Modules.pullback i).obj M) := inferInstance
  have h3' : FiniteDimensional k (cohomologyOverField k (i ≫ g)
      ((Scheme.Modules.pullback i).obj (Stacks.Duality.tensorModule M' P)) 0) :=
    hcoh _ (i ≫ g) inferInstance _ (isInvertible_pullback' i (Stacks.Duality.tensorModule M' P)) 0
  have h3 : FiniteDimensional k (cohomologyOverField k g S.X₃ 0) :=
    finiteDimensional_cohomologyOverField_pushforward_of_isClosedImmersion k i g _ 0 h3'
  have key := hh_le_of_shortExact g hS h1 h3
  have e2 : hh g S.X₂ 0 = hh g M 0 := finrank_cohomologyOverField_eq_of_iso k g e 0
  have e3 : hh g S.X₃ 0 = hh (i ≫ g) ((Scheme.Modules.pullback i).obj (Stacks.Duality.tensorModule M' P)) 0 :=
    (finrank_cohomologyOverField_pushforward_of_isClosedImmersion k i g _ 0).symm
  have e4 : hh (i ≫ g) ((Scheme.Modules.pullback i).obj (Stacks.Duality.tensorModule M' P)) 0 =
      hh (i ≫ g) ((Scheme.Modules.pullback i).obj M) 0 :=
    finrank_cohomologyOverField_eq_of_iso k (i ≫ g) ((Scheme.Modules.pullback i).mapIso e) 0
  rw [e2, e3, e4] at key
  exact key

end KLOS.HI.D

end
