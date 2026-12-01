module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Curve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Pos
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Formula

set_option maxSynthPendingDepth 3

/-!
# Black boxes from cluster `RR` (klos-B-hodge3), stated in the shape the `HI` assembly uses

To be replaced by the corresponding theorems of `KLOSDraft/Picard/HodgeRegular/RR/` once they land.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HI

variable {k : Type u} [Field k] {Y : Scheme.{u}} {g : Y ⟶ Spec (.of k)}

/-- Riemann–Roch (Snapper polynomial form) for `χ(D^{⊗n})`. -/
theorem need_rr_poly [IsProper g] [IsIntegral Y] [IsNoetherian Y] (hreg : IsRegular Y)
    (hdim : topologicalKrullDim Y = 2) (D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] :
    ∃ p : Polynomial ℚ, p.degree ≤ 2 ∧ p.coeff 2 = (intersect2 g hdim.le D D : ℚ) / 2 ∧
      ∀ n : ℤ, p.eval (n : ℚ) = (chi g (tw D n) : ℚ) := by
  obtain ⟨p, hdeg, hc, hev⟩ := KLOS.HodgeRR.riemannRoch_poly g D
    (SheafOfModules.unit Y.ringCatSheaf) hdim.le
  refine ⟨p, hdeg, hc, fun n => ?_⟩
  rw [hev]
  haveI : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2
      ((KLOS.HodgeRR.tpow D n).tensorObj (SheafOfModules.unit Y.ringCatSheaf)) :=
    isInvertible_tensorModule (KLOS.HodgeRR.tpow D n) _
  have e : tw D n ≅ (KLOS.HodgeRR.tpow D n).tensorObj (SheafOfModules.unit Y.ringCatSheaf) :=
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ (KLOS.HodgeRR.tpow D n) ≪≫
      (Stacks.SheafOfModules.Invertible.tensorProductRightUnitor _ _ (KLOS.HodgeRR.tpow D n)).symm
  rw [← KLOS.HodgeRR.chiInv_congr g e, KLOS.HodgeRR.chiInv_eq_sum g hdim.le]
  rfl

theorem need_bil_tw2_left [IsProper g] (hd : topologicalKrullDim Y ≤ 2) (D₁ D₂ E : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D₁]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D₂]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 E] (a b : ℤ) :
    intersect2 g hd (tw2 D₁ D₂ a b) E = a * intersect2 g hd D₁ E + b * intersect2 g hd D₂ E := by
  have e : tw2 D₁ D₂ a b ≅ (KLOS.HodgeRR.tpow D₁ a).tensorObj (KLOS.HodgeRR.tpow D₂ b) :=
    Stacks.SheafOfModules.Invertible.tensorProductIso _ _
      (Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ (KLOS.HodgeRR.tpow D₁ a))
      (Iso.refl _)
  rw [KLOS.HodgeRR.intersect2_congr_left g hd E e, KLOS.HodgeRR.intersect2_tensor_left,
    KLOS.HodgeRR.intersect2_tpow_left, KLOS.HodgeRR.intersect2_tpow_left]

theorem need_bil_tw_left [IsProper g] (hd : topologicalKrullDim Y ≤ 2) (D E : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 E] (n : ℤ) :
    intersect2 g hd (tw D n) E = n * intersect2 g hd D E := by
  have e : tw D n ≅ KLOS.HodgeRR.tpow D n :=
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ (KLOS.HodgeRR.tpow D n)
  rw [KLOS.HodgeRR.intersect2_congr_left g hd E e, KLOS.HodgeRR.intersect2_tpow_left]

theorem need_tensor_left [IsProper g] (hd : topologicalKrullDim Y ≤ 2) (M N E : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 E] :
    intersect2 g hd (Stacks.Duality.tensorModule M N) E = intersect2 g hd M E + intersect2 g hd N E :=
  KLOS.HodgeRR.intersect2_tensor_left g hd E M N

theorem need_dual_left [IsProper g] (hd : topologicalKrullDim Y ≤ 2) (M E : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 E] :
    intersect2 g hd (Stacks.Duality.dualModule M) E = - intersect2 g hd M E := by
  have e : (Stacks.Duality.dualModule M).tensorObj M ≅ SheafOfModules.unit Y.ringCatSheaf :=
    haveI : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M :=
      (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 inferInstance
    have hi := Stacks.SheafOfModules.Invertible.isIso_evaluation Y.presheaf Y.ringCatSheaf.2 M
    @asIso _ _ _ _ _ hi
  have h := KLOS.HodgeRR.intersect2_tensor_left g hd E (Stacks.Duality.dualModule M) M
  rw [KLOS.HodgeRR.intersect2_congr_left g hd E e, KLOS.HodgeRR.intersect2_unit_left] at h
  linarith

theorem need_iso_left [IsProper g] (hd : topologicalKrullDim Y ≤ 2) {M M' : Y.Modules}
    (e : M ≅ M') (N : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M']
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N] :
    intersect2 g hd M N = intersect2 g hd M' N :=
  KLOS.HodgeRR.intersect2_congr_left g hd N e

theorem need_unit_left [IsProper g] (hd : topologicalKrullDim Y ≤ 2) (N : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 N]
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (SheafOfModules.unit Y.ringCatSheaf)] :
    intersect2 g hd (SheafOfModules.unit Y.ringCatSheaf) N = 0 :=
  KLOS.HodgeRR.intersect2_unit_left g hd N

theorem need_pos_of_ample [IsProper g] [IsIntegral Y] [IsNoetherian Y]
    (hdim : topologicalKrullDim Y = 2) (A : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple Y A) : 0 < intersect2 g hdim.le A A :=
  KLOS.HodgeRR.intersect2_self_pos g hdim A hA

theorem need_exists_curve [IsProper g] [IsIntegral Y] [IsNoetherian Y] (hreg : IsRegular Y)
    (hdim : topologicalKrullDim Y = 2) (D : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 D] (hD : ¬ IsNumTrivial g D) :
    ∃ (E : Y.Modules) (_ : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 E),
      intersect2 g hdim.le D E ≠ 0 :=
  KLOS.HodgeRR.exists_intersect2_ne_zero_of_not_isNumTrivial g hreg hdim D hD

end KLOS.HI

end
