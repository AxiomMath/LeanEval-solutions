module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

set_option maxSynthPendingDepth 3

/-!
# Pullbacks commute with base change (fibre products of two base changed objects)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe v u

namespace KLOS.Family

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {Y Y' D G D' G' : C} {v : Y' ⟶ Y} {f : D ⟶ Y} {g : G ⟶ Y} {f' : D' ⟶ Y'} {g' : G' ⟶ Y'}
  {uf : D' ⟶ D} {ug : G' ⟶ G}

/-- If `D' = D ×_Y Y'` and `G' = G ×_Y Y'` then `D' ×_{Y'} G' = (D ×_Y G) ×_Y Y'`. -/
theorem isPullback_pullback_map (hf : IsPullback uf f' f v) (hg : IsPullback ug g' g v) :
    IsPullback (pullback.lift (pullback.fst f' g' ≫ uf) (pullback.snd f' g' ≫ ug)
        (by rw [Category.assoc, Category.assoc, hf.w, hg.w, ← Category.assoc, ← Category.assoc,
          pullback.condition]))
      (pullback.fst f' g' ≫ f') (pullback.fst f g ≫ f) v := by
  have h1 : IsPullback (pullback.snd f' g') (pullback.fst f' g') g' f' :=
    (IsPullback.of_hasPullback f' g').flip
  have h2 := h1.paste_horiz hg
  have h3 : IsPullback (pullback.lift (pullback.fst f' g' ≫ uf) (pullback.snd f' g' ≫ ug)
        (by rw [Category.assoc, Category.assoc, hf.w, hg.w, ← Category.assoc, ← Category.assoc,
          pullback.condition])) (pullback.fst f' g') (pullback.fst f g) uf := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f g) (v₁₃ := g) (h₂₂ := f) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback f g).flip
    rw [pullback.lift_snd, hf.w]
    exact h2
  exact h3.paste_vert hf

end KLOS.Family

end
