module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower

set_option maxSynthPendingDepth 3

/-!
# `A^{a d} ≅ (A^a)^{⊗ d}` (plumbing for `CIAssembly`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample

universe u

namespace KLOS.Ji.CIA

variable {X : Scheme.{u}}

theorem tensorPow_mul_aux (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (a : ℕ) :
    ∀ d : ℕ, Nonempty (tensorPowModule X A ((a * d : ℕ) : ℤ) ≅
      tensorPowModule X (tensorPowModule X A (a : ℤ)) (d : ℤ))
  | 0 => ⟨(tensorPowModuleZeroIso X A).trans (tensorPowModuleZeroIso X _).symm⟩
  | d + 1 => by
    obtain ⟨e⟩ := tensorPow_mul_aux A a d
    have h1 : tensorPowModule X A ((a * (d + 1) : ℕ) : ℤ) =
        tensorPowModule X A (((a * d : ℕ) : ℤ) + (a : ℤ)) := by
      simp [Nat.mul_succ]
    have h2 : tensorPowModule X (tensorPowModule X A (a : ℤ)) (((d + 1 : ℕ)) : ℤ) =
        tensorPowModule X (tensorPowModule X A (a : ℤ)) ((d : ℤ) + 1) := by
      rfl
    have i1 := tensorPowModuleAddIso X A ((a * d : ℕ) : ℤ) (a : ℤ)
    have i2 := tensorPowModuleAddIso X (tensorPowModule X A (a : ℤ)) (d : ℤ) 1
    have i3 := tensorPowModuleOneIso X (tensorPowModule X A (a : ℤ))
    refine ⟨?_⟩
    rw [h1, h2]
    exact i1.symm ≪≫ ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso e).app _ ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso i3.symm ≪≫ i2

theorem tpow_iso_tensorPow (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (a d : ℕ) :
    Nonempty (tpow X A (a * d) ≅ Stacks.Ample.tensorPowModule X (tpow X A a) (d : ℤ)) := by
  obtain ⟨e⟩ := tensorPow_mul_aux A a d
  haveI : IsInvertibleModule X (tpow X A a) :=
    inferInstanceAs (SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow X A a))
  exact ⟨KLOS.Gen.tpowIso A (a * d) ≪≫ e ≪≫
    (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso X _ _ (KLOS.Gen.tpowIso A a).symm d)⟩

end KLOS.Ji.CIA

end
