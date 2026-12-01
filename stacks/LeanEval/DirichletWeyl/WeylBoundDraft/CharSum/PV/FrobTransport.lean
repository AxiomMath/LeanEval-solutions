module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.BasePointChangeEquivalence
import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Frobenius transport along a preimmersion

For a preimmersion `g : X' ⟶ X` (e.g. the inclusion of a fibre), the geometric Frobenius element
at a closed point `z` of `X'` maps, after change of base point, to a conjugate of the geometric Frobenius
element at `g z`.  In a commutative target the conjugation disappears.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius Stacks.FundamentalGroup

universe u

namespace DirichletWeylBound.CharSum

section

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [IsPreimmersion g] (z : X')

lemma residueFieldMap_surjective_of_isPreimmersion :
    Function.Surjective (g.residueFieldMap z) := by
  intro a
  obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective (R := X'.presheaf.stalk z) a
  obtain ⟨c, hc⟩ := g.stalkMap_surjective z b
  refine ⟨X.residue (g z) c, ?_⟩
  have := congr(($(Scheme.residue_residueFieldMap g z)).hom c)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [this]
  simp only [hc]
  exact hb

lemma residueFieldMapDegree_eq_one_of_isPreimmersion [ConnectedSpace X] [ConnectedSpace X']
    (z : closedPoints X') [Finite (X'.residueField z.1)]
    [Finite (X.residueField (g.base z.1))] :
    residueFieldMapDegree g z = 1 := by
  letI := (g.residueFieldMap z.1).hom.toAlgebra
  have hs : Function.Surjective (algebraMap (X.residueField (g.base z.1)) (X'.residueField z.1)) :=
    residueFieldMap_surjective_of_isPreimmersion g z.1
  have hi : Function.Injective (algebraMap (X.residueField (g.base z.1)) (X'.residueField z.1)) :=
    RingHom.injective _
  unfold residueFieldMapDegree
  exact (AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨hi, hs⟩).toLinearEquiv.finrank_eq.symm.trans
    (Module.finrank_self _)

end

section

variable {X : Scheme.{u}} [ConnectedSpace X] {k : Type u} [Field k] [Finite k]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]

lemma etaleFundamentalGroupMulEquiv_symm_eq_basePointHom {x x' : GeometricPoint X}
    (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor x')
    (e : EtaleFundamentalGroup X x') :
    etaleFundamentalGroupMulEquiv t.symm e = etaleFundamentalGroupBasePointHom t e := by
  apply (etaleFundamentalGroupMulEquiv t).injective
  rw [etaleFundamentalGroupMulEquiv_basePointHom, ← etaleFundamentalGroupMulEquiv_trans]
  exact (congrArg (fun s => etaleFundamentalGroupMulEquiv s e) (Iso.symm_self_id t)).trans
    (Aut.ext (by rfl))

/-- Change of base point sends the geometric Frobenius element to a conjugate of the geometric
Frobenius element at the new base point. -/
lemma exists_basePointHom_geometricFrobeniusFamily_eq_conj {x x' : GeometricPoint X}
    (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor x') (y : closedPoints X) :
    ∃ a : EtaleFundamentalGroup X x,
      etaleFundamentalGroupBasePointHom t (geometricFrobeniusFamily f x' y) =
        a * geometricFrobeniusFamily f x y * a⁻¹ := by
  have := finite_residueField f y.1 y.2
  set s2 := (nonempty_finiteEtaleFiberFunctorIso X (geometricPointAt X y.1) x).some
  set s1 := (nonempty_finiteEtaleFiberFunctorIso X (geometricPointAt X y.1) x').some
  set p := s1 ≪≫ t.symm
  let a : EtaleFundamentalGroup X x := Aut.of (s2.symm ≪≫ p)
  have hpath : s2 ≪≫ a.asIso = p := by
    show s2 ≪≫ (s2.symm ≪≫ p) = p
    rw [Iso.self_symm_id_assoc]
  have hel := FrobeniusData.element_path_trans (frobeniusDataOfPath x y s2) a
  have hel' : (frobeniusDataOfPath x y p).element = a * (frobeniusDataOfPath x y s2).element * a⁻¹ := by
    rw [← hel, ← hpath]; rfl
  refine ⟨a, ?_⟩
  unfold geometricFrobeniusFamily
  rw [map_inv, ← etaleFundamentalGroupMulEquiv_symm_eq_basePointHom]
  have : etaleFundamentalGroupMulEquiv t.symm (frobeniusDataOfPath x' y s1).element =
      (frobeniusDataOfPath x y p).element := by
    exact (etaleFundamentalGroupMulEquiv_trans s1 t.symm
      (frobeniusDataOfPath x' y s1).localElement).symm
  rw [this, hel']
  group
  rfl

end

lemma GL_fin_one_conj {K : Type*} [Field K] (a b : GL (Fin 1) K) : a * b * a⁻¹ = b := by
  have : a * b = b * a := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  rw [this, mul_inv_cancel_right]

section

variable {X X' : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace X']
  {k k' : Type u} [Field k] [Finite k] [Field k'] [Finite k']
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  (f' : X' ⟶ Spec (.of k')) [LocallyOfFiniteType f']
  (g : X' ⟶ X) [IsPreimmersion g] (x' : GeometricPoint X') (xB : GeometricPoint X)
  (t : finiteEtaleFiberFunctor xB ≅ finiteEtaleFiberFunctor (x'.map g))
  {K : Type*} [Field K] (ρ : EtaleFundamentalGroup X xB →* GL (Fin 1) K)

/-- Along a preimmersion `g : X' ⟶ X`, the geometric Frobenius element at a closed point `z`
of `X'`, pushed to `π₁(X, xB)` and transported to the base point `xB`, has the same image under any
rank-one representation `ρ` as the geometric Frobenius element at `g z`. -/
theorem map_etaleFundamentalGroupBasePointHom_map_geometricFrobeniusFamily
    (z : closedPoints X') (y : closedPoints X) (hy : y.1 = g.base z.1) :
    ρ (etaleFundamentalGroupBasePointHom t
      (etaleFundamentalGroupMap g x' (geometricFrobeniusFamily f' x' z))) =
      ρ (geometricFrobeniusFamily f xB y) := by
  have hy' : g.base z.1 ∈ closedPoints X := hy ▸ y.2
  have := finite_residueField f' z.1 z.2
  have := finite_residueField f (g.base z.1) hy'
  obtain ⟨h, hh⟩ := exists_etaleFundamentalGroupMap_geometricFrobeniusFamily_eq_conj_pow g x' z hy' f f'
  obtain rfl : y = ⟨g.base z.1, hy'⟩ := Subtype.ext hy
  obtain ⟨a, ha⟩ := exists_basePointHom_geometricFrobeniusFamily_eq_conj f t ⟨g.base z.1, hy'⟩
  rw [hh, residueFieldMapDegree_eq_one_of_isPreimmersion, pow_one]
  simp only [map_mul, map_inv]
  rw [ha]
  simp only [map_mul, map_inv]
  rw [GL_fin_one_conj, GL_fin_one_conj]

end

end DirichletWeylBound.CharSum
