module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.RealData
public import LeanEval.Ore.Lie.ExcResidue.F4Three.Defs
public import LeanEval.Ore.Lie.ExcResidue.F4Three.LeviHom

/-!
# F4(3), piece (4): the element `ω = ṅ_w · t` and its action on the simple root elements
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcResidue
  CFSG.LeanEval.Ore.ExcSmall CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

theorem rootDiagUnit_fF4 (j : Fin Tag.F4.rank) :
    rootDiagUnit Tag.F4 (fF4 j) = torusElt Tag.F4 (ZMod 3) j (-1) :=
  (torusElt_eq_rootDiagUnit j (-1)).symm

theorem rootDiagUnit_bOf_mem (n : Fin Tag.F4.rank → Fin 2) :
    rootDiagUnit Tag.F4 (bOf n) ∈ adjointGroup Tag.F4 (ZMod 3) := by
  have : rootDiagUnit Tag.F4 (bOf n) =
      (rootDiagUnit Tag.F4 (fF4 0)) ^ (n 0).val * (rootDiagUnit Tag.F4 (fF4 1)) ^ (n 1).val *
        (rootDiagUnit Tag.F4 (fF4 2)) ^ (n 2).val * (rootDiagUnit Tag.F4 (fF4 3)) ^ (n 3).val := by
    show (rootDiagUnitHom Tag.F4 (ZMod 3)) (bOf n) = _
    unfold bOf
    simp only [map_mul, map_pow]
    rfl
  rw [this]
  simp only [rootDiagUnit_fF4]
  exact mul_mem (mul_mem (mul_mem (pow_mem (torusElt_mem_adjointGroup _ _) _)
    (pow_mem (torusElt_mem_adjointGroup _ _) _)) (pow_mem (torusElt_mem_adjointGroup _ _) _))
    (pow_mem (torusElt_mem_adjointGroup _ _) _)

/-- the inverter `ω = ṅ_w · t` -/
@[expose] def omegaM (n : Fin Tag.F4.rank → Fin 2) : ModGL Tag.F4 (ZMod 3) :=
  nWord Tag.F4 (ZMod 3) wF4 * rootDiagUnit Tag.F4 (bOf n)

theorem omegaM_mem (n : Fin Tag.F4.rank → Fin 2) : omegaM n ∈ adjointGroup Tag.F4 (ZMod 3) :=
  mul_mem (nWord_mem wF4) (rootDiagUnit_bOf_mem n)

/-- the conditions on the torus correction (from `exists_corr`) -/
@[expose] def CorrOK (n : Fin Tag.F4.rank → Fin 2) : Prop :=
  (∀ j : Fin Tag.F4.rank, (j.val = 0 ∨ j.val = 1 ∨ j.val = 3) →
      (((wordSign Tag.F4 wF4 (sgl j) : ℤ) : ZMod 3) * ((rootChar (bOf n) (sgl j) : (ZMod 3)ˣ) : ZMod 3) = 1 ∧
      ((wordSign Tag.F4 wF4 (-(sgl j)) : ℤ) : ZMod 3) *
        ((rootChar (bOf n) (-(sgl j)) : (ZMod 3)ˣ) : ZMod 3) = 1)) ∧
    torAct Tag.F4 wF4 (fF4 2) = fF4 2 * fF4 3

theorem omega_conj_pinnedX (n : Fin Tag.F4.rank → Fin 2) {α : Fin Tag.F4.rank → ℤ}
    (hα : IsRoot Tag.F4 α) (c : ZMod 3) :
    omegaM n * pinnedX Tag.F4 (ZMod 3) α c * (omegaM n)⁻¹ =
      pinnedX Tag.F4 (ZMod 3) (wordImage Tag.F4 wF4 α)
        (((wordSign Tag.F4 wF4 α : ℤ) : ZMod 3) * (((rootChar (bOf n) α : (ZMod 3)ˣ) : ZMod 3) * c)) := by
  calc omegaM n * pinnedX Tag.F4 (ZMod 3) α c * (omegaM n)⁻¹
      = nWord Tag.F4 (ZMod 3) wF4 * (rootDiagUnit Tag.F4 (bOf n) * pinnedX Tag.F4 (ZMod 3) α c *
          (rootDiagUnit Tag.F4 (bOf n))⁻¹) * (nWord Tag.F4 (ZMod 3) wF4)⁻¹ := by
        simp only [omegaM]; group
    _ = _ := by
        rw [rootDiagUnit_conj_pinnedX _ hα, nWord_conj_pinnedX_signed _ hα]

theorem omega_xUnit {n : Fin Tag.F4.rank → Fin 2} (hn : CorrOK n) {j : Fin Tag.F4.rank}
    (hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 3) (c : ZMod 3) :
    omegaM n * xUnit Tag.F4 (ZMod 3) j c * (omegaM n)⁻¹ = xUnit Tag.F4 (ZMod 3) (swp j) c := by
  have hroot : IsRoot Tag.F4 (sgl j) := isRoot_single Tag.F4 j
  have h1 := omega_conj_pinnedX n hroot c
  rw [img_pos j hj, ← mul_assoc, (hn.1 j hj).1, one_mul] at h1
  have e1 : xUnit Tag.F4 (ZMod 3) j c = pinnedX Tag.F4 (ZMod 3) (sgl j) c := (pinnedX_single Tag.F4 (ZMod 3) j c).symm
  have e2 : xUnit Tag.F4 (ZMod 3) (swp j) c = pinnedX Tag.F4 (ZMod 3) (sgl (swp j)) c :=
    (pinnedX_single Tag.F4 (ZMod 3) _ c).symm
  rw [e1, e2, h1]

theorem omega_yUnit {n : Fin Tag.F4.rank → Fin 2} (hn : CorrOK n) {j : Fin Tag.F4.rank}
    (hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 3) (c : ZMod 3) :
    omegaM n * yUnit Tag.F4 (ZMod 3) j c * (omegaM n)⁻¹ = yUnit Tag.F4 (ZMod 3) (swp j) c := by
  have hroot : IsRoot Tag.F4 (-(sgl j)) := IsRoot.neg (isRoot_single Tag.F4 j)
  have h1 := omega_conj_pinnedX n hroot c
  rw [img_neg j hj, ← mul_assoc, (hn.1 j hj).2, one_mul] at h1
  have e1 : yUnit Tag.F4 (ZMod 3) j c = pinnedX Tag.F4 (ZMod 3) (-(sgl j)) c :=
    (pinnedX_neg_single Tag.F4 (ZMod 3) j c).symm
  have e2 : yUnit Tag.F4 (ZMod 3) (swp j) c = pinnedX Tag.F4 (ZMod 3) (-(sgl (swp j))) c :=
    (pinnedX_neg_single Tag.F4 (ZMod 3) _ c).symm
  rw [e1, e2, h1]

theorem omega_tz {n : Fin Tag.F4.rank → Fin 2} (hn : CorrOK n) :
    omegaM n * torusElt Tag.F4 (ZMod 3) 2 (-1) * (omegaM n)⁻¹ =
      torusElt Tag.F4 (ZMod 3) 2 (-1) * torusElt Tag.F4 (ZMod 3) 3 (-1) := by
  rw [← rootDiagUnit_fF4, ← rootDiagUnit_fF4, ← rootDiagUnit_mul, ← hn.2,
    ← nWord_conj_rootDiagUnit]
  calc omegaM n * rootDiagUnit Tag.F4 (fF4 2) * (omegaM n)⁻¹
      = nWord Tag.F4 (ZMod 3) wF4 * (rootDiagUnit Tag.F4 (bOf n) * rootDiagUnit Tag.F4 (fF4 2) *
          (rootDiagUnit Tag.F4 (bOf n))⁻¹) * (nWord Tag.F4 (ZMod 3) wF4)⁻¹ := by
        simp only [omegaM]; group
    _ = _ := by
        have hcomm : rootDiagUnit Tag.F4 (bOf n) * rootDiagUnit Tag.F4 (fF4 2) *
            (rootDiagUnit Tag.F4 (bOf n))⁻¹ = rootDiagUnit Tag.F4 (fF4 2) := by
          rw [← rootDiagUnit_mul, mul_comm (bOf n) (fF4 2), rootDiagUnit_mul, mul_inv_cancel_right]
        rw [hcomm]

end CFSG.LeanEval.Ore.ExcResidue.F4Three
