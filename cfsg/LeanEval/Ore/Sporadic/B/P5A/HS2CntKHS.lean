module

public import LeanEval.Ore.Sporadic.B.P5A.HS2CntK
public import Certificates.Kernel.HS100.Chain
public import CFSG.RankThree.Native.FiveKit
public import CFSG.RankThree.Native.HSMcLSmall
import CFSG.Certificates.Kernel.Misc.SetCodesSound
import CFSG.Certificates.Kernel.Misc.ArrEnumUnpack
import CFSG.Certificates.Kernel.BfsPinSetSound

/-!
# `|C_P(X)|` for a packed permutation `X` of `Fin 100`, by the kernel counting search
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native

theorem hw100 : szOK 100 7 = true := by decide +kernel

theorem card_cent_hs100P_K {X : ℕ} (hX : permB 100 7 X = true) {rels : List (ℕ × ℕ × ℕ)}
    (hr1 : ∀ r ∈ rels, r.2.2 < 5 ∧ r.1 < 5 ∧ r.2.1 < 5)
    (hr2 : (rels.all fun r => Nat.beq
        (pg 7 (mask 7) (ppow 100 7 (mask 7) (pidn 100 7) X r.2.2) (pg 7 (mask 7) HC.BP r.1))
        (pg 7 (mask 7) HC.BP r.2.1)) = true) {N : ℕ}
    (hcnt : cntK 100 7 HC.LR HC.TR HC.BP X (fun e => ppow 100 7 (mask 7) (pidn 100 7) X e) rels 5 0
      (pidn 100 7) ≤ N) :
    Nat.card (Subgroup.centralizer {permOfArr 100 (unpack 100 7 X)} ⊓ hs100P :
      Subgroup (Equiv.Perm (Fin 100))) ≤ N := by
  have hvalid : validA 100 (unpack 100 7 X) = true := CFSG.KC.BfsPin.validA_unpack hX
  have hrep := rep_of_validA hvalid
  have hbc : hs100Chain.baseCount = 5 := by
    rw [← hs100ChainArrays.base_size]; decide
  have hxs : ∀ e < (pow5A 100 (unpack 100 7 X)).size, (pow5A 100 (unpack 100 7 X))[e]! =
      unpack 100 7 (ppow 100 7 (mask 7) (pidn 100 7) X e) := by
    intro e he
    rw [getElem!_pos _ e he]
    simp only [pow5A, Array.getElem_ofFn]
    exact pow_unpack' hw100 hX e
  have hsz5 : (pow5A 100 (unpack 100 7 X)).size = 5 := by simp [pow5A]
  have hbaseP : ∀ t < 5, hs100BaseArr[t]! = pg 7 (mask 7) HC.BP t := binds.2.2.2.2.2.2
  have hbl : ∀ t < 5, pg 7 (mask 7) HC.BP t < 100 := by decide +kernel
  have hrels' : ∀ r ∈ rels, r.2.2 < (pow5A 100 (unpack 100 7 X)).size ∧
      r.1 < hs100BaseArr.size ∧ r.2.1 < hs100BaseArr.size ∧
      ((pow5A 100 (unpack 100 7 X))[r.2.2]!)[hs100BaseArr[r.1]!]! = hs100BaseArr[r.2.1]! := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hr1 r hr
    have hbs : hs100BaseArr.size = 5 := by decide
    refine ⟨by rw [hsz5]; exact h1, by rw [hbs]; exact h2, by rw [hbs]; exact h3, ?_⟩
    rw [hxs _ (by rw [hsz5]; exact h1), hbaseP _ h2, hbaseP _ h3, CFSG.KC.Misc.SetCodes.unpack_getElem! (hbl _ h2)]
    have := (List.all_eq_true.1 hr2) r hr
    exact Nat.eq_of_beq_eq_true this
  have h1 := CFSG.LeanEval.Ore.P5A.card_cent_inf_original_le hs100ChainArrays
    (CFSG.Certificates.chainCheckFacts hs100_chain_check.1) hs100Chain_valid hrep (rep_pow5A hrep) hrels'
  have h2 := cntK_sound binds HC.perm HC.hl rfl hX hxs (fun r hr => by rw [hsz5]; exact (hr1 r hr).1)
    (by norm_num : 0 < 5)
  rw [hbc] at h1
  rw [hs100P_eq_original]
  rw [← h2] at h1
  exact h1.trans hcnt

end CFSG.LeanEval.Ore.P5A
