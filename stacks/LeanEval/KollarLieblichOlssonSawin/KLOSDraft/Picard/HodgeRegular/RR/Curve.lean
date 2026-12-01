module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Cartier
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Intersect2
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorIntersectionProper
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheaf

set_option maxSynthPendingDepth 3

/-!
# `(L · 𝒪(C))` is the degree of `L` on an integral curve `C` of a regular surface
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.HodgeRR

attribute [local instance] AlgebraicGeometry.isInvertible_update

theorem isEffectiveCartierDivisor_integralComponentAt {Y : Scheme.{u}} [IsIntegral Y]
    (hreg : AlgebraicGeometry.IsRegular Y) {z : Y} (hz : Order.coheight z = 1) :
    Stacks.Divisors.IsEffectiveCartierDivisor (Stacks.Chow.integralComponentAt z) :=
  Stacks.Divisors.isEffectiveCartierDivisor_of_isLocallyPrincipal _
    (integralComponentAt_ne_bot hz) (isLocallyPrincipal_integralComponentAt hreg hz)

section

variable {k : Type u} [Field k] {X Z : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

theorem inum_congr {d d' : ℕ} (e : d = d') (i i' : Z ⟶ X) [IsClosedImmersion i]
    [IsClosedImmersion i'] (hi : i = i') (hd : topologicalKrullDim Z ≤ d)
    (hd' : topologicalKrullDim Z ≤ d') (L : Fin d → X.Modules) (L' : Fin d' → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)]
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L' j)]
    (hL : ∀ j : Fin d, L j = L' (Fin.cast e j)) :
    intersectionNumber k f i d hd L = intersectionNumber k f i' d' hd' L' := by
  subst e hi
  have : L = L' := funext fun j => hL j
  subst this
  rfl

end

/-- **The curve link.** On a regular integral proper surface `Y`, for every invertible `D` and
every point `z` whose closure is a curve, there is an invertible `E = 𝒪(C)` with
`(D · E) = deg_D(C)` (`cycleDegree`). -/
theorem cycleDegree_eq_intersect2 {Y : Scheme.{u}} {k : Type u} [Field k]
    (g : Y ⟶ Spec (.of k)) [IsProper g] [IsIntegral Y]
    (hreg : AlgebraicGeometry.IsRegular Y) (hdim : topologicalKrullDim Y = 2) (D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] {z : Y}
    (hz : Order.height z = 1) :
    ∃ (E : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 E),
      KLOS.cycleDegree k g D z = KLOS.intersect2 g hdim.le D E := by
  have hcz := coheight_eq_one_of_height_eq_one hdim hz
  have hC := isEffectiveCartierDivisor_integralComponentAt hreg hcz
  set Dv := Stacks.Chow.integralComponentAt z with hDv
  haveI : Stacks.Divisors.IsEffectiveCartierDivisor Dv := hC
  let E : Y.Modules := Stacks.Divisors.invertibleSheaf Dv
  haveI hE : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 E :=
    Stacks.Divisors.isInvertible_invertibleSheaf Dv
  refine ⟨E, hE, ?_⟩
  have hd2 : topologicalKrullDim Y ≤ ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hdim]; norm_num
  have key := intersectionNumber_eq_of_isEffectiveCartierDivisor' k g (𝟙 Y) 1 hd2 ![E, D] Dv
    ((Scheme.Modules.pullbackId Y).app E)
  rw [intersect2_comm', intersect2_eq_intersectionNumber]
  have h1 : intersectionNumber k g (𝟙 Y) 2 hdim.le ![E, D] =
      intersectionNumber k g (𝟙 Y) (1 + 1) hd2 ![E, D] := rfl
  rw [h1, key]
  have hle : topologicalKrullDim Dv.subscheme ≤ (((Order.height z).toNat : ℕ) : WithBot ℕ∞) := by
    have hh : (Order.height z).toNat = 1 := by rw [hz]; rfl
    rw [hh]
    exact topologicalKrullDim_subscheme_le_of_isEffectiveCartierDivisor_of_isProper k g (𝟙 Y) 1
      hd2 Dv
  unfold KLOS.cycleDegree
  rw [dif_pos hle]
  have hh : (Order.height z).toNat = 1 := by rw [hz]; rfl
  exact inum_congr g hh _ _ (Category.comp_id _).symm _ _ _ _ (fun j => by
    rw [Subsingleton.elim (Fin.cast hh j) 0]; rfl)

/-- If `D` is not numerically trivial on a regular integral proper surface then
`(D · E) ≠ 0` for some invertible `E` (namely `𝒪(C)` for a curve `C` of nonzero degree). -/
theorem exists_intersect2_ne_zero_of_not_isNumTrivial {Y : Scheme.{u}} {k : Type u} [Field k]
    (g : Y ⟶ Spec (.of k)) [IsProper g] [IsIntegral Y]
    (hreg : AlgebraicGeometry.IsRegular Y) (hdim : topologicalKrullDim Y = 2) (D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D]
    (h : ¬ KLOS.IsNumTrivial g D) :
    ∃ (E : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 E),
      KLOS.intersect2 g hdim.le D E ≠ 0 := by
  unfold KLOS.IsNumTrivial at h
  push Not at h
  obtain ⟨z, hz, hne⟩ := h
  obtain ⟨E, hE, hEq⟩ := cycleDegree_eq_intersect2 g hreg hdim D hz
  exact ⟨E, hE, hEq ▸ hne⟩

end KLOS.HodgeRR
end
