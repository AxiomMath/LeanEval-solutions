module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.TensorPowerClass
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.IntegralDivisorGeneration

set_option maxSynthPendingDepth 3

/-!
# The class of `L^{⊗ m'}` when `L ~ m H` and `G ~ m' H`

`[L^{⊗ m'}] = m' m [H] = m [G]` in `Cl(X)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

attribute [local instance] isInvertible_sheafObj_of_presheaf

/-- **`[L^{⊗ m'}] = m • [G]`.** -/
theorem weilDivisorClassOfInvertibleSheaf_tensorPower_eq (H : CodimOne X)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ)
    (hL : HasDivClass L (m • primeDiv H)) (G : CodimOne X) (m' : ℕ)
    (hG : LinEquiv X (primeDiv G) (m' • primeDiv H)) :
    haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m' : ℤ)) :=
      isInvertible_tensorPower L (m' : ℤ)
    weilDivisorClassOfInvertibleSheaf X
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m' : ℤ)) =
      (((m : ℤ) • (codimOneEquivPrimeDivisor X G).toWeilDivisor : WeilDivisor X) :
        weilDivisorClassGroup X) := by
  set e := codimOneEquivPrimeDivisor X
  set H' := e H
  set Z := e G
  have hsingle : ∀ (x : CodimOne X) (W : PrimeDivisor X),
      primeDiv x (e.symm W) = (e x).toWeilDivisor.val W := by
    intro x W
    by_cases hW : W = e x
    · subst hW
      simp [primeDiv]
    · rw [PrimeDivisor.toWeilDivisor_val_of_ne hW]
      have : e.symm W ≠ x := fun h => hW (by rw [← h, Equiv.apply_symm_apply])
      simp [primeDiv, Pi.single_apply, this]
  -- `[L] = m [H]`
  obtain ⟨W, hW, hWc⟩ := hL
  have hW' : W = (m : ℤ) • H'.toWeilDivisor := by
    refine Subtype.ext (funext fun Y => ?_)
    have := hW (e.symm Y)
    rw [Equiv.apply_symm_apply] at this
    rw [this]
    change ((m • primeDiv H) (e.symm Y)) = (m : ℤ) * H'.toWeilDivisor.val Y
    rw [Pi.smul_apply, hsingle, nsmul_eq_mul]
  -- `[G] = m' [H]`
  have hE : IsPrincipal X ((Z.toWeilDivisor - (m' : ℤ) • H'.toWeilDivisor).val ∘ e) := by
    have hG' : IsPrincipal X (primeDiv G - m' • primeDiv H) := hG
    convert hG' using 2
    funext x
    change Z.toWeilDivisor.val (e x) - (m' : ℤ) * H'.toWeilDivisor.val (e x) =
      primeDiv G x - (m' • primeDiv H) x
    rw [Pi.smul_apply, nsmul_eq_mul, ← hsingle G, ← hsingle H, Equiv.symm_apply_apply]
  have hGH := (isPrincipal_iff_class_eq_zero _).mp hE
  have hGH' : ((Z.toWeilDivisor : WeilDivisor X) : weilDivisorClassGroup X) =
      (m' : ℤ) • ((H'.toWeilDivisor : WeilDivisor X) : weilDivisorClassGroup X) := by
    rw [← QuotientAddGroup.mk_zsmul, ← sub_eq_zero, ← QuotientAddGroup.mk_sub]
    exact hGH
  rw [weilDivisorClassOfInvertibleSheaf_tensorPower L m']
  change m' • weilDivisorClassOfInvertibleSheaf X L = _
  rw [hWc, hW', QuotientAddGroup.mk_zsmul, QuotientAddGroup.mk_zsmul, hGH', ← natCast_zsmul,
    smul_smul, smul_smul, mul_comm]

end KLOS

end
