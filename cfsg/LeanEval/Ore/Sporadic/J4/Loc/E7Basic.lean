module

public import CFSG.Sporadic.J4.QT2LocFiveProofBase
public import CFSG.Sporadic.J4.QT2LocFiveNative
public import Certificates.Kernel.J4Q.QTBase
public import CFSG.Certificates.Kernel.J4Q.RepQT2B
import CFSG.Certificates.Kernel.Common.Harness
public import CFSG.Sporadic.J4.QT2LocNative
public import CFSG.Sporadic.J4.QTRankWitNative

/-!
# `x7 = xJ₁ xJ₂⁻¹`: membership in `Hj`, order 7, and its action on `E = 2^11`
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.KC.J4Q CFSG.KD.J4Q CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT
open CFSG.Sporadic.J4.QT2 CertificateChecks.KernelJ4Q Matrix

@[expose] noncomputable def x7 : J := wordProd xJ [2, -3]

theorem x7_letters : ∀ ℓ ∈ ([2, -3] : List Int), ℓ ∈ letters := by
  intro ℓ hℓ
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hℓ ⊢
  omega

theorem x7_mem_Hj : x7 ∈ Hj := wordProd_mem_Hj x7_letters

@[expose] def x7Rows : Array V2 := wordRows (locMats ()) (locInvs ()) [2, -3]

@[expose] def chkX7Pow : Bool := eqRows (powRows x7Rows 7) idRows

theorem x7_enc : WfA x7Rows ∧ encR x7Rows = wordJ c rm one [L0, L1, L2] [L0i, L1i, L2i] [2, -3] :=
  enc_wordRows hK loc_gens loc_invs [2, -3]

theorem chkX7Pow_true : chkX7Pow = true := by
  unfold chkX7Pow
  rw [eqRows_of (pow_enc hK x7_enc 7) (id_enc hK)]
  quickRfl

theorem x7_pow (hM : MatFacts) : x7 ^ 7 = 1 := by
  apply Mx_injective
  have h := chkX7Pow_true
  unfold chkX7Pow at h
  rw [map_pow, map_one]
  have e : Mx x7 = rowsMatrix x7Rows := Mx_wordProd hM [2, -3]
  rw [e, ← rowsMatrix_powRows, eqRows_iff.1 h, rowsMatrix_idRows]

/-- the word `[2,-3]` acts on `E = 2^11` as a self-map of `[0,2048)` -/
@[expose] def chkX7Masks : Bool :=
  (List.range 2048).all (fun c => decide (([2, -3] : List Int).foldr act c < 2048))

theorem x7Masks_ok : chkX7Masks = true := by quickRfl

end CFSG.LeanEval.Ore.J4Loc
