module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Formula
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Num

set_option maxSynthPendingDepth 3

/-!
# The Euler characteristic of a numerically trivial twist

For a numerically trivial invertible sheaf `L` on a proper surface (`(L · N) = 0` for every
invertible `N`), `χ(L ⊗ M) = χ(M)` for every invertible `M`, given Serre duality for invertible
sheaves with respect to an invertible dualizing sheaf `ω`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Descent.Lnt.G3

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]
  (hd : topologicalKrullDim X ≤ 2)

/-- `χ(L ⊗ M) = χ(L) + χ(M) - χ(𝒪)` when `(L · M) = 0`. -/
theorem chi_tensor_of_intersect2_eq_zero (L M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (h : KLOS.intersect2 f hd L M = 0) :
    HodgeRR.chiInv f (L.tensorObj M) =
      HodgeRR.chiInv f L + HodgeRR.chiInv f M - HodgeRR.chiInv f (HodgeRR.unitMod X) := by
  have := HodgeRR.intersect2_eq_chi f hd L M
  omega

/-- A numerically trivial invertible sheaf has the Euler characteristic of `𝒪`. -/
theorem chi_eq_unit_of_numTriv (L ω : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 ω]
    (hSD : ∀ (F : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F],
      HodgeRR.chiInv f F = HodgeRR.chiInv f ((HodgeRR.tpow F (-1)).tensorObj ω))
    (hL : ∀ (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N],
      KLOS.intersect2 f hd L N = 0) :
    HodgeRR.chiInv f L = HodgeRR.chiInv f (HodgeRR.unitMod X) := by
  have := HodgeRR.rr_of_duality f hd L ω hSD
  rw [hL L, hL ω] at this
  omega

/-- **K1.** `χ(L ⊗ M) = χ(M)` for `L` numerically trivial and `M` invertible. -/
theorem chi_tensor_of_numTriv (L M ω : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 ω]
    (hSD : ∀ (F : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F],
      HodgeRR.chiInv f F = HodgeRR.chiInv f ((HodgeRR.tpow F (-1)).tensorObj ω))
    (hL : ∀ (N : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N],
      KLOS.intersect2 f hd L N = 0) :
    HodgeRR.chiInv f (L.tensorObj M) = HodgeRR.chiInv f M := by
  have h1 := chi_tensor_of_intersect2_eq_zero f hd L M (hL M)
  have h2 := chi_eq_unit_of_numTriv f hd L ω hSD hL
  omega

/-- The same for a class `x` in the numerically trivial subgroup of `Pic`. -/
theorem chi_tensor_of_mem_numTrivSubgroup (hdim : topologicalKrullDim X = 2)
    (L M ω : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 ω]
    (hSD : ∀ (F : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F],
      HodgeRR.chiInv f F = HodgeRR.chiInv f ((HodgeRR.tpow F (-1)).tensorObj ω))
    (hL : Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L inferInstance ∈
      numTrivSubgroup f hdim) :
    HodgeRR.chiInv f (L.tensorObj M) = HodgeRR.chiInv f M := by
  refine chi_tensor_of_numTriv f hdim.le L M ω hSD fun N _ => ?_
  have := (mem_numTrivSubgroup f hdim).1 hL
    (Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf N inferInstance)
  rwa [pic2_class] at this

end KLOS.Descent.Lnt.G3
