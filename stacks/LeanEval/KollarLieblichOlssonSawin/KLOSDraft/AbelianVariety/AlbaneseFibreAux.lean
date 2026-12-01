module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace

set_option maxSynthPendingDepth 3

/-!
# Base change of projective space along a morphism of the base
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

/-- The map `ℙᵐ_T ⟶ ℙᵐ_V` induced by `g : T ⟶ V`. -/
def projectiveSpaceMap (m : ℕ) {T V : Scheme.{u}} (g : T ⟶ V) :
    projectiveSpaceOver m T ⟶ projectiveSpaceOver m V :=
  pullback.map _ _ _ _ g (𝟙 _) (𝟙 _) (Subsingleton.elim _ _) (by simp)

@[reassoc]
theorem projectiveSpaceMap_fst (m : ℕ) {T V : Scheme.{u}} (g : T ⟶ V) :
    projectiveSpaceMap m g ≫ (projectiveSpaceOver m V ↘ V) =
      (projectiveSpaceOver m T ↘ T) ≫ g := by
  unfold projectiveSpaceMap
  exact pullback.lift_fst _ _ _

theorem isPullback_projectiveSpaceMap (m : ℕ) {T V : Scheme.{u}} (g : T ⟶ V) :
    IsPullback (projectiveSpaceMap m g) (projectiveSpaceOver m T ↘ T)
      (projectiveSpaceOver m V ↘ V) g := by
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := terminal.from _)
    (v₁₃ := terminal.from _) ?_ ?_ ?_
  · have h := (IsPullback.of_hasPullback (terminal.from T)
      (terminal.from (projectiveSpaceAtUniverse.{u} m))).flip
    have e : projectiveSpaceMap m g ≫ pullback.snd (terminal.from V)
        (terminal.from (projectiveSpaceAtUniverse.{u} m)) =
        pullback.snd (terminal.from T) (terminal.from (projectiveSpaceAtUniverse.{u} m)) := by
      unfold projectiveSpaceMap
      exact pullback.lift_snd _ _ _
    rw [e, Subsingleton.elim (g ≫ terminal.from V) (terminal.from T)]
    exact h
  · exact projectiveSpaceMap_fst m g
  · exact (IsPullback.of_hasPullback (terminal.from V)
      (terminal.from (projectiveSpaceAtUniverse.{u} m))).flip

theorem exists_preimage_projectiveSpaceMap (m : ℕ) {T V : Scheme.{u}} (g : T ⟶ V)
    (z : projectiveSpaceOver m V) (t : T) (h : (projectiveSpaceOver m V ↘ V) z = g t) :
    ∃ w : projectiveSpaceOver m T, projectiveSpaceMap m g w = z ∧
      (projectiveSpaceOver m T ↘ T) w = t := by
  obtain ⟨w, h1, h2⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_projectiveSpaceMap m g) z t h
  exact ⟨w, h1, h2⟩

end KLOS.AV

end
