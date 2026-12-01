module

public import LeanEval.Ore.Lie.ExcResidue.WeylConjTor
public import LeanEval.Ore.Lie.ExcResidue.E6ThreeNegOneRad
public import LeanEval.Ore.Lie.ExcResidue.E6ThreeTorus

/-!
# E6(3): the central element `z = π(-I)` and `ṅ_β` on `τ₁ = α₂^∨(-1)`

* `zE6 := rootDiagUnit zA`, `zA = (−1 at α₂, 1 elsewhere)`;
* `ṅ_β τ₁ ṅ_β⁻¹ = z τ₁` and `ṅ_β² = z`;
* `π(−I) = z`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- the torus parameters of `z = π(−I)`: `α₂`-character `−1`, others `1` -/
@[expose] def zA : Fin Tag.E6.rank → (ZMod 3)ˣ := fun l => if l = ⟨1, by decide⟩ then -1 else 1

@[expose] def zE6 : ModGL Tag.E6 (ZMod 3) := rootDiagUnit Tag.E6 zA

theorem nB_tau1_param :
    torAct Tag.E6 uE6 (torPhi Tag.E6 iE6 (torActInv Tag.E6 uE6 a1E6)) = zA * a1E6 := by
  decide +kernel

theorem nB_sq_param :
    torAct Tag.E6 uE6 (fun j => (-1 : (ZMod 3)ˣ) ^ Tag.E6.cartan iE6 j) = zA := by
  decide +kernel

theorem zA_sq : zA * zA = 1 := by decide +kernel

theorem zA_eq_prod : zA = fun l => (-1 : (ZMod 3)ˣ) ^ Tag.E6.cartan (nodeE6 0) l *
    (-1 : (ZMod 3)ˣ) ^ Tag.E6.cartan (nodeE6 2) l * (-1 : (ZMod 3)ˣ) ^ Tag.E6.cartan (nodeE6 4) l := by
  decide +kernel

theorem nB_tau1 : nB * tau1E6 * nB⁻¹ = zE6 * tau1E6 := by
  rw [nB, tau1E6, zE6, nRefl_conj_rootDiagUnit, nB_tau1_param, rootDiagUnit_mul]

theorem nB_sq : nB * nB = zE6 := by
  have hP : weylElt Tag.E6 (ZMod 3) iE6 1 * weylElt Tag.E6 (ZMod 3) iE6 1 =
      torusElt Tag.E6 (ZMod 3) iE6 (-1) := weylElt_mul_self Tag.E6 (ZMod 3) iE6 1
  have : nB * nB = nWord Tag.E6 (ZMod 3) uE6 *
      (weylElt Tag.E6 (ZMod 3) iE6 1 * weylElt Tag.E6 (ZMod 3) iE6 1) *
        (nWord Tag.E6 (ZMod 3) uE6)⁻¹ := by
    simp only [nB, nRefl]; group
  rw [this, hP, torusElt_eq_rootDiagUnit]
  have h := nWord_conj_rootDiagUnit (K := ZMod 3) uE6
    (fun j => (-1 : (ZMod 3)ˣ) ^ Tag.E6.cartan iE6 j)
  rw [nB_sq_param] at h
  exact h

theorem zE6_sq : zE6 * zE6 = 1 := by
  rw [zE6, ← rootDiagUnit_mul, zA_sq, rootDiagUnit_one]

theorem zE6_comm_tau1 : zE6 * tau1E6 = tau1E6 * zE6 := by
  rw [zE6, tau1E6, ← rootDiagUnit_mul, ← rootDiagUnit_mul, mul_comm]

end CFSG.LeanEval.Ore.ExcResidue.E6Three
