module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.RiemannRoch
public import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtensionGeneral

set_option maxSynthPendingDepth 3

/-!
# Riemann–Roch with the canonical class, from Serre duality

On a proper surface, if `χ(F) = χ(F^{-1} ⊗ ω)` for invertible `F` (Serre duality in dimension 2),
then `2 χ(M) = 2 χ(𝒪) + (M·M) - (M·ω)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRR

attribute [local instance] AlgebraicGeometry.isInvertible_update

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

/-- On a proper scheme of dimension `≤ 2`, `χ` is the alternating sum of `h⁰, h¹, h²`. -/
theorem chiInv_eq_sum (hd : topologicalKrullDim X ≤ 2) (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    chiInv f M = ∑ i ∈ Finset.range 3,
      (-1 : ℤ) ^ i * (Module.finrank k (cohomologyOverField k f M i) : ℤ) := by
  have := SheafOfModules.isCoherent_of_isInvertible k f M
  unfold chiInv
  rw [eulerCharacteristic_eq_finsum]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro n hn
  simp only [Function.mem_support, ne_eq] at hn
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  replace h := Nat.not_lt.1 h
  apply hn
  have hz := isZero_cohomologyOverField_of_topologicalKrullDim_le k f M
    (d := 2) (i := n) (by exact_mod_cast hd) (by omega)
  have : Subsingleton (cohomologyOverField k f M n) := by
    have := (ModuleCat.isZero_iff_subsingleton).1 hz
    exact this
  simp [Module.finrank_zero_of_subsingleton]

section
variable (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- `L^{-1} ⊗ L ≅ 𝒪`. -/
def tpowNegTensorIso : (tpow L (-1)).tensorObj L ≅ unitMod X :=
  (Stacks.SheafOfModules.Invertible.tensorPowerSuccIso X.presheaf X.ringCatSheaf.2 L (-1)) ≪≫
    Stacks.SheafOfModules.Invertible.tensorPowerReindex X.presheaf X.ringCatSheaf.2 L
      (by norm_num : (-1 : ℤ) + 1 = 0)

end

variable (hd : topologicalKrullDim X ≤ 2) (M : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]

theorem chi_tpow_neg_add : chiInv f (tpow M (-1)) + chiInv f M =
    2 * chiInv f (unitMod X) + KLOS.intersect2 f hd M M := by
  have h := intersect2_eq_chi f hd (tpow M (-1)) M
  have h2 := intersect2_tpow_left f hd M M (-1)
  rw [chiInv_congr f (tpowNegTensorIso M)] at h
  linarith

/-- **Riemann–Roch with the canonical class**, given Serre duality `χ(F) = χ(F⁻¹ ⊗ ω)` for
invertible `F`. -/
theorem rr_of_duality (ω : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 ω]
    (hSD : ∀ (F : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 F],
      chiInv f F = chiInv f ((tpow F (-1)).tensorObj ω)) :
    2 * chiInv f M = 2 * chiInv f (unitMod X) + KLOS.intersect2 f hd M M -
      KLOS.intersect2 f hd M ω := by
  have h1 := chi_tpow_neg_add f hd M
  have hω : chiInv f ω = chiInv f (unitMod X) := by
    rw [hSD ω, chiInv_congr f (tpowNegTensorIso ω)]
  have h2 := intersect2_eq_chi f hd (tpow M (-1)) ω
  have h3 := intersect2_tpow_left f hd M ω (-1)
  have h4 := hSD M
  linarith

end KLOS.HodgeRR
end
