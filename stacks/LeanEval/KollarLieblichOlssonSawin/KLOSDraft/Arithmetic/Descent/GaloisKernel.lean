module

public import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackPower
public import StacksFrontier.AlgebraicGeometry.NormInvertible.BaseChange
public import StacksFrontier.AlgebraicGeometry.PicardGroup.TensorPower
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.FieldTarget

set_option maxSynthPendingDepth 3

/-!
# The kernel of `Pic(X) → Pic(X_L)` is killed by `[L : K]`

For a finite field extension `L / K` and any `K`-scheme `X`, the kernel of the pullback
`Pic(X) → Pic(X ×_K Spec L)` is killed by `[L : K]`. Proof: `X_L → X` is finite locally free of
rank `d = [L : K]` (a base change of `Spec L → Spec K`), and the norm of Stacks Tag 0BCY satisfies
`Norm(f^* ℒ) ≅ ℒ^{⊗ d}`, so `d • x = Norm(f^* x) = 0` if `f^* x = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks

universe u

namespace KLOS.Descent

/-- **`pic_baseChange_kernel_torsion`.** -/
theorem pic_baseChange_kernel_torsion {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
    (x : X.picardGroup)
    (hx : Stacks.SheafOfModules.pullbackPicardHom
      (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L)))) x = 0) :
    Module.finrank K L • x = 0 := by
  set d := Module.finrank K L with hd_def
  have hd : 0 < d := Module.finrank_pos
  have h1 : Morphisms.IsFiniteLocallyFreeOfRank
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) d :=
    (Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module K L d).mpr
      ((Module.isFiniteLocallyFreeOfRank_iff_finrank_eq (K := K) L d).mpr ⟨inferInstance, rfl⟩)
  have sq : IsPullback (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
      (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L))))
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) p :=
    (IsPullback.of_hasPullback _ _).flip
  haveI := h1
  have h2 := Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback (d := d) sq
  have := Morphisms.isFinite_of_isFiniteLocallyFreeOfRank
    (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L)))) d
  set f := pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  have key := Divisors.hasNormPullbackPower_normPicardData f d
    (Divisors.finiteLocallyFreeNormOfRank f d hd).1
  obtain ⟨M, hM, rfl⟩ := SheafOfModules.exists_picardClass_eq X.presheaf
    X.ringCatIsSheaf x
  have e1 := SheafOfModules.pullbackPicardHom_picardClass f M hM
  have e2 := key M hM
  have e3 := SheafOfModules.picardClass_tensorPower X.presheaf X.ringCatIsSheaf M (d : ℤ)
  have e5 := e2.symm.trans
    ((congrArg (Divisors.normPicardData f d
      (Divisors.finiteLocallyFreeNormOfRank f d hd).1).picardMap (e1.symm.trans hx)).trans
      (map_zero _))
  rw [e5] at e3
  simpa using e3.symm

/-- Torsion form: a class that dies in `Pic(X_L)` has finite additive order. -/
theorem isOfFinAddOrder_of_pullback_eq_zero {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
    (x : X.picardGroup)
    (hx : Stacks.SheafOfModules.pullbackPicardHom
      (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K L)))) x = 0) :
    IsOfFinAddOrder x :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨Module.finrank K L, Module.finrank_pos, pic_baseChange_kernel_torsion p x hx⟩

end KLOS.Descent

end
