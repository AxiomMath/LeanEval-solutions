module

public import Mathlib.AlgebraicGeometry.Properties
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureStalkDimension
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension

set_option maxSynthPendingDepth 3

/-!
# Dimension of local rings along a closed integral subscheme of a finite type `k`-scheme
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Lsim.Dense

open Stacks.Chow in
theorem ringKrullDim_stalk_add_of_closedImmersion {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsIntegral X]
    {Zs : Scheme.{u}} [IsIntegral Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι] (z : Zs)
    (n : ℕ) (hn : topologicalKrullDim X = n) (m : ℕ) (hm : topologicalKrullDim Zs = m) :
    ringKrullDim (Zs.presheaf.stalk z) + ((n - m : ℕ) : ℕ∞) =
      ringKrullDim (X.presheaf.stalk (ι z)) := by
  classical
  have hδ : ∀ (s : (fieldChowSituation k).S), IsClosed ({s} : Set _) →
      (fieldChowSituation k).dimensionFunction s = 0 := fun _ _ => rfl
  obtain ⟨d, hd⟩ := relativeDimension_isDimensionFunction
    (fieldChowSituation k).isUniversallyCatenary (fieldChowSituation k).dimensionFunction f
  have hgX : IsGenericPoint (genericPoint X) (Set.univ : Set X) :=
    (IrreducibleSpace.isIrreducible_univ X).isGenericPoint_genericPoint isClosed_univ
  have hgZ : IsGenericPoint (genericPoint Zs) (Set.univ : Set Zs) :=
    (IrreducibleSpace.isIrreducible_univ Zs).isGenericPoint_genericPoint isClosed_univ
  have h1 := topologicalKrullDim_eq_relativeDimension_toNat (fieldChowSituation k) hδ f (𝟙 X)
    (genericPoint X) hgX
  have h2 := topologicalKrullDim_eq_relativeDimension_toNat (fieldChowSituation k) hδ f ι
    (genericPoint Zs) hgZ
  have hnn := relativeDimension_nonneg (fieldChowSituation k) hδ f
  rw [hn] at h1
  rw [hm] at h2
  have h1' : n = (d (genericPoint X)).toNat := by
    rw [hd]; exact_mod_cast h1
  have h2' : m = (d (ι (genericPoint Zs))).toNat := by
    rw [hd]; exact_mod_cast h2
  have hX := ringKrullDim_stalk_eq_dimensionFunction_sub_genericPoint d (ι z)
  have hZ := ringKrullDim_stalk_eq_dimensionFunction_sub_genericPoint
    (pullbackDimensionFunctionClosed ι.isClosedEmbedding d) z
  simp only [pullbackDimensionFunctionOfClosedEmbedding_apply] at hZ
  have hle : ∀ x y : X, x ⤳ y → d y ≤ d x := by
    intro x y hxy
    by_cases h : x = y
    · subst h; exact le_rfl
    · exact (d.strictAnti_specializes hxy h).le
  have hz : d (ι z) ≤ d (ι (genericPoint Zs)) :=
    hle _ _ ((genericPoint_specializes z).map ι.continuous)
  have hzX : d (ι z) ≤ d (genericPoint X) := hle _ _ (genericPoint_specializes _)
  have hab : d (ι (genericPoint Zs)) ≤ d (genericPoint X) := hle _ _ (genericPoint_specializes _)
  have ha := hnn (genericPoint X)
  have hb := hnn (ι (genericPoint Zs))
  rw [← hd] at ha hb
  rw [hX, hZ]
  have key : (d (genericPoint X) - d (ι z)).toNat =
      (d (ι (genericPoint Zs)) - d (ι z)).toNat + (n - m) := by
    rw [h1', h2']; omega
  rw [key]
  push_cast
  rfl

end KLOS.Lsim.Dense

end
