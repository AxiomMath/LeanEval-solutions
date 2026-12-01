module

public import LeanEval.Ore.Sporadic.HNC2A.QMain

/-!
# HN, the block `C(2A)`: `C_PH(z0) = Kp` and `|Kp| ≥ 177408000`, the `CExt` for the certificate
-/

public section

set_option maxRecDepth 1000000

namespace CFSG.LeanEval.Ore.HNC2A

open CFSG.LeanEval.Ore.HNCls _root_.Ore.HNFix CFSG.Sporadic.HNSchreier
open CFSG.LeanEval.Ore.CertKitFast.HNC2A.Q (data)

theorem hC_z0 (h1 : Nat.card (Subgroup.centralizer ({wordPH [0]} : Set PH)) ≤ 177408000) :
    Nat.card (Subgroup.centralizer ({z0} : Set PH)) ≤ 2 * data.order := by
  have ho : data.order = 88704000 := rfl
  have hxz : ∀ l ∈ xzW, l < 4 := xzW_lt
  have e := eqB_sound (u := [0] ++ xzW) (v := xzW ++ zW)
    (fun l hl => by
      rcases List.mem_append.1 hl with h | h
      · simp at h; omega
      · exact hxz l h)
    (fun l hl => by
      rcases List.mem_append.1 hl with h | h
      · exact hxz l h
      · exact kExp_lt zk l h) eq_xz
  have e' : wordPH [0] * wordPH xzW = wordPH xzW * z0 := Subtype.ext (by
    show wordPerm [0] * wordPerm xzW = wordPerm xzW * wordPerm zW
    rw [wordPerm_append, wordPerm_append] at e
    exact e)
  have e2 : wordPH xzW * z0 * (wordPH xzW)⁻¹ = wordPH [0] := by
    rw [← e']; group
  have := card_cent_le_conj z0 (wordPH xzW)
  rw [e2] at this
  rw [ho]; omega

end CFSG.LeanEval.Ore.HNC2A
