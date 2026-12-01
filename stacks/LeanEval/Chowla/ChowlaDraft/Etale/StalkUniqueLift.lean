module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.SmoothBaseChangeAb
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleBaseChangeAbFinite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.EtaleBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.StalkwiseCriterion
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleDerivedIdentity
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Stalk of a finite pushforward with a unique lift
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
  Stacks.EtaleCohomology

universe u

namespace ChowlaDraft

/-- The base change of `f` along `y` has the single point `s (closed point)`, where
`s = (x, 𝟙)` is the section induced by `x`. -/
def UniqueLiftPoint {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω]
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (hxy : x ≫ f = y) : Prop :=
  ∀ q : ↥(pullback f y),
    q = (pullback.lift x (𝟙 _) (by simpa using hxy) : Spec (.of Ω) ⟶ pullback f y).base
      (IsLocalRing.closedPoint Ω)

/-- Geometric heart: the section `s` of the base change is a universal homeomorphism. -/
theorem universalHomeomorphism_lift_section {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (hxy : x ≫ f = y) (hP : UniqueLiftPoint f x y hxy) :
    UniversalHomeomorphism (pullback.lift x (𝟙 _) (by simpa using hxy) :
      Spec (.of Ω) ⟶ pullback f y) := by
  set s : Spec (.of Ω) ⟶ pullback f y := pullback.lift x (𝟙 _) (by simpa using hxy) with hs
  have hsπ : s ≫ pullback.snd f y = 𝟙 _ := by rw [hs]; exact pullback.lift_snd _ _ _
  haveI : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id _ _ hsπ
  rw [universalHomeomorphism_iff_integral_universallyInjective_surjective]
  refine ⟨inferInstance, inferInstance, ⟨fun q => ⟨_, (hP q).symm⟩⟩⟩

/-- **(Stalk of a finite pushforward with a unique lift, Stacks 03QP)** Let `f` be finite, `x` a
geometric point of `X` and `y = x ≫ f`.  If the base change `X ×_Y Spec Ω` of `f` along `y` has the
single point given by `x` (`UniqueLiftPoint`), then the stalk of `f_* F` at `y` is the stalk of `F`
at `x`.  (The single-point hypothesis is necessary: uniqueness of the `Ω`-lift alone is not enough
since `Ω` is only separably closed, so points with purely inseparable residue extensions of `Ω`
contribute to the stalk of `f_* F`.) -/
theorem nonempty_stalk_pushforward_iso_of_unique_lift {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (hxy : x ≫ f = y) (hP : UniqueLiftPoint f x y hxy)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Nonempty ((smallEtaleStalkAb y).obj ((smallEtalePushforwardAb f).obj F) ≅
      (smallEtaleStalkAb x).obj F) := by
  set s : Spec (.of Ω) ⟶ pullback f y := pullback.lift x (𝟙 _) (by simpa using hxy) with hs
  have hUH : UniversalHomeomorphism s := universalHomeomorphism_lift_section f x y hxy hP
  have sq : IsPullback (pullback.snd f y) (pullback.fst f y) y f :=
    (IsPullback.of_hasPullback f y).flip
  haveI := isIso_smallEtaleBaseChangeAb_of_isFinite y f (pullback.snd f y) (pullback.fst f y) sq
  -- base change iso
  let bc := asIso ((smallEtaleBaseChangeAb y f (pullback.snd f y) (pullback.fst f y) sq.w).app F)
  haveI := isEquivalence_smallEtalePushforwardAb_of_universalHomeomorphism s
  have hsπ : s ≫ pullback.snd f y = 𝟙 _ := by rw [hs]; exact pullback.lift_snd _ _ _
  have hsx : s ≫ pullback.fst f y = x := by rw [hs]; exact pullback.lift_fst _ _ _
  let E := (smallEtalePushforwardAb s).asEquivalence
  let G := (smallEtalePullbackAb (pullback.fst f y)).obj F
  have hPi : (smallEtalePushforwardAb (pullback.snd f y)).obj G ≅
      (smallEtalePullbackAb s).obj G :=
    ((smallEtalePushforwardAb (pullback.snd f y)).mapIso (E.counitIso.app G).symm) ≪≫
      ((smallEtalePushforwardAbCompIso s (pullback.snd f y)).app (E.inverse.obj G)) ≪≫
      ((smallEtalePushforwardAbIdOf _ hsπ).app (E.inverse.obj G)) ≪≫
      (Adjunction.leftAdjointUniq (smallEtaleAdjunctionAb s) E.symm.toAdjunction).symm.app G
  have e1 := (smallEtalePullbackStalkAbIso y (𝟙 _)).app ((smallEtalePushforwardAb f).obj F)
  have e2 := (smallEtaleStalkAb (𝟙 (Spec (.of Ω)))).mapIso bc
  have e3 := (smallEtaleStalkAb (𝟙 (Spec (.of Ω)))).mapIso hPi
  have e4 := (smallEtalePullbackStalkAbIso s (𝟙 _)).app G
  have e5 := (smallEtalePullbackStalkAbIso (pullback.fst f y) s).app F
  have c1 : 𝟙 (Spec (.of Ω)) ≫ y = y := Category.id_comp _
  have c2 : 𝟙 (Spec (.of Ω)) ≫ s = s := Category.id_comp _
  rw [c1] at e1
  rw [c2] at e4
  rw [hsx] at e5
  exact ⟨e1.symm ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5⟩

end ChowlaDraft
