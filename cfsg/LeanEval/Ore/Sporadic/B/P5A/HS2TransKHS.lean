module

public import LeanEval.Ore.Sporadic.B.P5A.HS2TransK
public import LeanEval.Ore.Sporadic.B.P5A.HS2CntKHS
import CFSG.Certificates.Kernel.Misc.SetCodesSound
import CFSG.Certificates.Kernel.Misc.ArrEnumUnpack
import CFSG.Certificates.Kernel.BfsPinSetSound

/-!
# No transporter in `hs100P` between two packed permutations of `Fin 100` (kernel counting search)
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

theorem no_transporter_hs100P {X Y : ℕ} (hX : permB 100 7 X = true) (hY : permB 100 7 Y = true)
    {rels : List (ℕ × ℕ × ℕ)}
    (hr1 : ∀ r ∈ rels, r.2.2 < 5 ∧ r.1 < 5 ∧ r.2.1 < 5)
    (hr2 : (rels.all fun r => Nat.beq
        (pg 7 (mask 7) (ppow 100 7 (mask 7) (pidn 100 7) X r.2.2) (pg 7 (mask 7) HC.BP r.1))
        (pg 7 (mask 7) HC.BP r.2.1)) = true)
    (hcnt : cntKTr 100 7 HC.LR HC.TR HC.BP X Y
      (fun e => ppow 100 7 (mask 7) (pidn 100 7) Y e) rels 5 0 (pidn 100 7) = 0) :
    ∀ p ∈ hs100P, p * permOfArr 100 (unpack 100 7 X) ≠ permOfArr 100 (unpack 100 7 Y) * p := by
  have hvalid : validA 100 (unpack 100 7 X) = true := CFSG.KC.BfsPin.validA_unpack hX
  have hvalidY : validA 100 (unpack 100 7 Y) = true := CFSG.KC.BfsPin.validA_unpack hY
  have hrep := rep_of_validA hvalid
  have hrepY := rep_of_validA hvalidY
  have hbc : hs100Chain.baseCount = 5 := by
    rw [← hs100ChainArrays.base_size]; decide
  have hxs : ∀ e < (pow5A 100 (unpack 100 7 X)).size, (pow5A 100 (unpack 100 7 X))[e]! =
      unpack 100 7 (ppow 100 7 (mask 7) (pidn 100 7) X e) := by
    intro e he
    rw [getElem!_pos _ e he]
    simp only [pow5A, Array.getElem_ofFn]
    exact pow_unpack' hw100 hX e
  have hys : ∀ e < (pow5A 100 (unpack 100 7 Y)).size, (pow5A 100 (unpack 100 7 Y))[e]! =
      unpack 100 7 (ppow 100 7 (mask 7) (pidn 100 7) Y e) := by
    intro e he
    rw [getElem!_pos _ e he]
    simp only [pow5A, Array.getElem_ofFn]
    exact pow_unpack' hw100 hY e
  have hsz5 : (pow5A 100 (unpack 100 7 X)).size = 5 := by simp [pow5A]
  have hsz5Y : (pow5A 100 (unpack 100 7 Y)).size = 5 := by simp [pow5A]
  have hbaseP : ∀ t < 5, hs100BaseArr[t]! = pg 7 (mask 7) HC.BP t := binds.2.2.2.2.2.2
  have hbl : ∀ t < 5, pg 7 (mask 7) HC.BP t < 100 := by decide +kernel
  have hrels' : ∀ r ∈ rels, r.2.2 < (pow5A 100 (unpack 100 7 X)).size ∧
      r.2.2 < (pow5A 100 (unpack 100 7 Y)).size ∧
      r.1 < hs100BaseArr.size ∧ r.2.1 < hs100BaseArr.size ∧
      ((pow5A 100 (unpack 100 7 X))[r.2.2]!)[hs100BaseArr[r.1]!]! = hs100BaseArr[r.2.1]! := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hr1 r hr
    have hbs : hs100BaseArr.size = 5 := by decide
    refine ⟨by rw [hsz5]; exact h1, by rw [hsz5Y]; exact h1, by rw [hbs]; exact h2,
      by rw [hbs]; exact h3, ?_⟩
    rw [hxs _ (by rw [hsz5]; exact h1), hbaseP _ h2, hbaseP _ h3,
      CFSG.KC.Misc.SetCodes.unpack_getElem! (hbl _ h2)]
    have := (List.all_eq_true.1 hr2) r hr
    exact Nat.eq_of_beq_eq_true this
  have h2 := cntKTr_sound binds HC.perm HC.hl rfl hX rfl hY hys
    (fun r hr => by rw [hsz5Y]; exact (hr1 r hr).1) (by norm_num : 0 < 5)
  have := no_trans_original_of_cnt_zero hs100ChainArrays
    (CFSG.Certificates.chainCheckFacts hs100_chain_check.1) hs100Chain_valid hrep hrepY
    (rep_pow5A hrep) (rep_pow5A hrepY) hrels' (by rw [hbc, ← h2]; exact hcnt)
  rw [hs100P_eq_original]
  exact this

end CFSG.LeanEval.Ore.P5A
