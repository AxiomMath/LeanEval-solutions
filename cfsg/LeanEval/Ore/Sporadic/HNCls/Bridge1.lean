module

public import LeanEval.Ore.Sporadic.HNCls.KW
public import CFSG.Sporadic.HN.Local.Main
public import CFSG.Sporadic.HN.Local.TypeFacts
import all CFSG.Sporadic.HN.Commutant
import all CFSG.Sporadic.HN.Local.Main
import all CFSG.Blueprint.MatrixSeedIdentification
import all Certificates.Data.CFSGNative.HN.Data
import all CFSG.Blueprint.NativeSporadic
import all CFSG.Sporadic.HNSchreier.Faithful

/-!
# Bridge, part 1: the Local matrix model and the Faithful permutation model agree on the seeds

`ψ : J dHN ≃* PH` sends the Local generators `a, b` to `a0, a1`.
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.F5 CFSG.Blueprint CFSG.Sporadic.HN.Local CFSG.Sporadic.HN.LocalK
open CFSG.Sporadic.HNSchreier

theorem hnEquiv_mat (u : NativeSporadic.HN) : mat dHN (hnEquiv u) = u.val.val := by
  unfold hnEquiv
  unfold seedEquiv'
  rfl

private theorem seedA_eq : dHN.seedA = NativeSporadic.HNSeed1 := rfl
private theorem seedB_eq : dHN.seedB = NativeSporadic.HNSeed2 := rfl

theorem mA_dHN : (mA dHN : Matrix (Fin 133) (Fin 133) (ZMod 5)) = matA := by
  rw [matA_eq]
  show NativeSporadic.decode 5 dHN.d 1 dHN.seedA = _
  rw [seedA_eq]; rfl

theorem mB_dHN : (mB dHN : Matrix (Fin 133) (Fin 133) (ZMod 5)) = matB := by
  rw [matB_eq]
  show NativeSporadic.decode 5 dHN.d 1 dHN.seedB = _
  rw [seedB_eq]; rfl

/-- the iso from the Local matrix model to the Faithful permutation model (same matrices) -/
@[expose] noncomputable def psi : J dHN ≃* PH := (hnEquiv.symm.trans hnEquivJ).trans jEquivP

theorem hnEquivJ_symm_mat (g : J dHN) : matJ (hnEquivJ (hnEquiv.symm g)) = mat dHN g := by
  rw [hnEquivJ_mat, ← hnEquiv_mat, MulEquiv.apply_symm_apply]

theorem psi_apply (g : J dHN) : psi g = jEquivP (hnEquivJ (hnEquiv.symm g)) := by
  unfold psi
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]

theorem jEquivP_aJ : ((jEquivP aJ : PH) : Equiv.Perm X) = a0 :=
  Equiv.ext fun i => by rw [jEquivP_apply]; exact (MulAction.toPerm_apply aJ i).symm

theorem jEquivP_bJ : ((jEquivP bJ : PH) : Equiv.Perm X) = a1 :=
  Equiv.ext fun i => by rw [jEquivP_apply]; exact (MulAction.toPerm_apply bJ i).symm

theorem hnEquivJ_symm_a : hnEquivJ (hnEquiv.symm (a dHN)) = aJ := by
  have e1 : mat dHN (a dHN) = mA dHN :=
    mat_a' (det_ne_zero_of_pow_eq_one' (by norm_num) Certificates.certificate3166.1)
  apply matJ_injective
  have e3 : matJ (hnEquivJ (hnEquiv.symm (a dHN))) = mat dHN (a dHN) := hnEquivJ_symm_mat _
  refine e3.trans (e1.trans ?_)
  exact mA_dHN.trans mat_aJ.symm

theorem hnEquivJ_symm_b : hnEquivJ (hnEquiv.symm (b dHN)) = bJ := by
  have e1 : mat dHN (b dHN) = mB dHN :=
    mat_b' (det_ne_zero_of_pow_eq_one' (by norm_num) Certificates.certificate3166.2.1)
  apply matJ_injective
  have e3 : matJ (hnEquivJ (hnEquiv.symm (b dHN))) = mat dHN (b dHN) := hnEquivJ_symm_mat _
  refine e3.trans (e1.trans ?_)
  exact mB_dHN.trans mat_bJ.symm

theorem psi_a : (psi (a dHN) : Equiv.Perm X) = a0 := by
  rw [psi_apply, hnEquivJ_symm_a]; exact jEquivP_aJ

theorem psi_b : (psi (b dHN) : Equiv.Perm X) = a1 := by
  rw [psi_apply, hnEquivJ_symm_b]; exact jEquivP_bJ

end CFSG.LeanEval.Ore.HNCls
