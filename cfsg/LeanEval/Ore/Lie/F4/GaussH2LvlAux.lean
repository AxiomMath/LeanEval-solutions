module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import CFSG.LieType.Chevalley.EvenOddCentralizerRadicalOpposite

/-!
# H2′ level lemmas: translating `LabelRaises` for height / degree homomorphisms to `RaisesHt`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley.EvenOddRadical

variable {τ : Tag} {K : Type} [Field K]

/-- The height as an `ℝ`-valued additive homomorphism. -/
@[expose] def htHom (τ : Tag) : (Fin τ.rank → ℤ) →+ ℝ where
  toFun v := (height v : ℝ)
  map_zero' := by simp [height]
  map_add' u v := by simp [height, Finset.sum_add_distrib]

theorem gradeBy_htHom (a : Label τ) : gradeBy (htHom τ) a = (a.weight : ℝ) := by
  rw [Label.weight_eq_height_latticeWeight]; rfl

theorem height_sub' (u v : Fin τ.rank → ℤ) : height (u - v) = height u - height v := by
  simp [height, Finset.sum_sub_distrib]

theorem parabolicDegree_single_eq (i : Fin τ.rank) (d : Fin τ.rank → ℤ) :
    parabolicDegree τ {i} d = height d - d i := by
  classical
  unfold parabolicDegree
  rw [show height d - d i = ∑ l, (d l - if l = i then d i else 0) by
    simp [height, Finset.sum_sub_distrib]]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l = i <;> simp [h]

/-- If every `{i}`-degree of `d` is `≥ 1` and `height d ≥ 1`, then `height d ≥ 2`. -/
theorem two_le_height_of_deg (d : Fin τ.rank → ℤ) (h1 : 1 ≤ height d)
    (h : ∀ i, 1 ≤ parabolicDegree τ {i} d) : 2 ≤ height d := by
  by_contra hc
  have h2 : height d = 1 := by omega
  have hs : ∑ i : Fin τ.rank, (1 : ℤ) ≤ ∑ i, parabolicDegree τ {i} d :=
    Finset.sum_le_sum fun i _ => h i
  simp only [parabolicDegree_single_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at hs
  have : ∑ i, d i = height d := rfl
  rw [this, h2] at hs
  simp at hs

theorem two_le_of_deg {a c : Label τ} (h1 : c.weight + 1 ≤ a.weight)
    (h : ∀ i : Fin τ.rank, degreeHom τ {i} c.latticeWeight + 1 ≤ degreeHom τ {i} a.latticeWeight) :
    c.weight + 2 ≤ a.weight := by
  rw [Label.weight_eq_height_latticeWeight, Label.weight_eq_height_latticeWeight] at h1 ⊢
  have key := two_le_height_of_deg (a.latticeWeight - c.latticeWeight)
    (by rw [height_sub']; omega) (fun i => by
      have := h i
      rw [degreeHom_apply, degreeHom_apply] at this
      have h' : parabolicDegree τ {i} c.latticeWeight + 1 ≤ parabolicDegree τ {i} a.latticeWeight := by
        exact_mod_cast this
      rw [sub_eq_add_neg, parabolicDegree_add, parabolicDegree_neg]
      omega)
  rw [height_sub'] at key
  omega

end CFSG.LeanEval.Ore.Chev
