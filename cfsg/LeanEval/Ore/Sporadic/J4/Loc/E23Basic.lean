module

public import CFSG.Sporadic.J4.QT2LocFiveProofBase
public import CFSG.Sporadic.J4.QT2LocFiveNative
public import Certificates.Kernel.J4Q.QTBase
public import CFSG.Certificates.Kernel.J4Q.RepQT2B
import CFSG.Certificates.Kernel.Common.Harness
public import CFSG.Sporadic.J4.QT2LocNative
public import CFSG.Sporadic.J4.QTRankWitNative

/-!
# `x23 = xJ₀`: membership in `Hj`, order 23, and its action on `E = 2^11`
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.KC.J4Q CFSG.KD.J4Q CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT
open CFSG.Sporadic.J4.QT2 CertificateChecks.KernelJ4Q Matrix

@[expose] noncomputable def x23 : J := wordProd xJ [1]

theorem x23_letters : ∀ ℓ ∈ ([1] : List Int), ℓ ∈ letters := by
  intro ℓ hℓ
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hℓ ⊢
  omega

theorem x23_mem_Hj : x23 ∈ Hj := wordProd_mem_Hj x23_letters

@[expose] def x23Rows : Array V2 := wordRows (locMats ()) (locInvs ()) [1]

@[expose] def chkX23Pow : Bool := eqRows (powRows x23Rows 23) idRows

theorem x23_enc : WfA x23Rows ∧ encR x23Rows = wordJ c rm one [L0, L1, L2] [L0i, L1i, L2i] [1] :=
  enc_wordRows hK loc_gens loc_invs [1]

theorem chkX23Pow_true : chkX23Pow = true := by
  unfold chkX23Pow
  rw [eqRows_of (pow_enc hK x23_enc 23) (id_enc hK)]
  quickRfl

theorem x23_pow (hM : MatFacts) : x23 ^ 23 = 1 := by
  apply Mx_injective
  have h := chkX23Pow_true
  unfold chkX23Pow at h
  rw [map_pow, map_one]
  have e : Mx x23 = rowsMatrix x23Rows := Mx_wordProd hM [1]
  rw [e, ← rowsMatrix_powRows, eqRows_iff.1 h, rowsMatrix_idRows]

@[expose] def chkX23Masks : Bool :=
  (List.range 2048).all (fun c => decide (act 1 c < 2048)) && (wordFixed' ).length == 1 &&
    act 1 1 != 1
where wordFixed' : List Nat := (List.range 2048).filter fun c => act 1 c == c

theorem x23Masks_ok : chkX23Masks = true := by quickRfl

end CFSG.LeanEval.Ore.J4Loc
