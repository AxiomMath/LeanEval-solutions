module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Additivity
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf: calculus of the bundled intersection numbers `inum`

Permutation invariance, additivity in a slot, and multiplicativity for tensor powers.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsProper f]

theorem inum_perm (n : ℕ) (hn : topologicalKrullDim X ≤ n) (Ls : Fin n → Inv X)
    (σ : Equiv.Perm (Fin n)) : inum f n hn (Ls ∘ σ) = inum f n hn Ls := by
  unfold inum
  exact intersectionNumber_comp_perm k f (𝟙 X) n hn (fun j => (Ls j).1) σ

theorem inum_split (n : ℕ) (hn : topologicalKrullDim X ≤ n) (Ls : Fin n → Inv X) (j : Fin n)
    (Q R : Inv X)
    (e : (Ls j).1 ≅ (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.2)⟩).obj Q.1).obj R.1)) :
    inum f n hn Ls = inum f n hn (Function.update Ls j Q) + inum f n hn (Function.update Ls j R) := by
  unfold inum
  exact intersectionNumber_tensor k f (𝟙 X) n hn j (fun q => (Ls q).1)
    (fun q => (Function.update Ls j Q q).1) (fun q => (Function.update Ls j R q).1)
    (fun q hq => by simp [Function.update_of_ne hq])
    (fun q hq => by simp [Function.update_of_ne hq]) (by simpa using e)

theorem inum_tpow (n : ℕ) (hn : topologicalKrullDim X ≤ n) (Ls : Fin n → Inv X) (j : Fin n)
    (m : ℕ) (Q : Inv X)
    (e : Q.1 = Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 (Ls j).1
      (m : ℤ)) :
    inum f n hn (Function.update Ls j Q) = m * inum f n hn Ls := by
  unfold inum
  have := intersectionNumber_update_tensorPower k f (𝟙 X) n hn (fun q => (Ls q).1) j m
  convert this using 2
  funext q
  by_cases h : q = j
  · subst h
    unfold Function.update
    simpa using e
  · unfold Function.update
    simp [h]

end KLOS.P648.Hodge

end
