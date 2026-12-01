module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcS0
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS1
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS2
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS3
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS4
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS5
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS6
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS7
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS8
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS9
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS10
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS11
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS12
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS13
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS14
public import LeanEval.Ore.Sporadic.M3B.Syl.HcS15

/-!
# M-3B P9 (Sylow-2 data): every involution of `T̄` has its normal-form bit vector in `Iv`
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

theorem scan_all : ∀ p < 16, scanC letMT Iv (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) 10 4
    (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letMT invMT (preW 4 0 p)).1 p = true := by
  intro p hp
  interval_cases p
  · exact scan_0
  · exact scan_1
  · exact scan_2
  · exact scan_3
  · exact scan_4
  · exact scan_5
  · exact scan_6
  · exact scan_7
  · exact scan_8
  · exact scan_9
  · exact scan_10
  · exact scan_11
  · exact scan_12
  · exact scan_13
  · exact scan_14
  · exact scan_15

theorem preW_bounds : ∀ d k v, ∀ c ∈ preW d k v, c % 2 = 0 ∧ k ≤ c / 2 ∧ c / 2 < k + d
  | 0, k, v, c, hc => by simp [preW] at hc
  | d + 1, k, v, c, hc => by
    simp only [preW, List.mem_append] at hc
    rcases hc with hc | hc
    · split_ifs at hc
      · simp at hc; subst hc; simp
      · simp at hc
    · have := preW_bounds d (k + 1) (v / 2) c hc
      omega

theorem hcmT : ∀ j < 14, letMT.getD j 0 = cM 128 ((gT j : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) :=
  fun j hj => (hletT j hj).1

theorem pk_preW (d k v : ℕ) (hd : k + d ≤ 14) :
    (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letMT invMT (preW d k v)).1 =
      cM 128 ((nfr gT d k v : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  rw [← evalW_preW d k v]
  exact pk_wordG gT 14 letMT invMT (fun l hl => (hletT l hl).1) (fun l hl => (hletT l hl).2) _
    (fun c hc => by have := preW_bounds d k v c hc; omega)

theorem inv_in_Iv : ∀ v < 2 ^ 14, nfr gT 14 0 v * nfr gT 14 0 v = 1 → v = 0 ∨ v ∈ Iv := by
  intro v hv hsq
  have hsplit := nfr_split gT 4 10 0 v
  have hp : v % 2 ^ 4 < 16 := Nat.mod_lt _ (by norm_num)
  have hu : v / 2 ^ 4 < 2 ^ 10 := by omega
  have hscan := scan_all (v % 2 ^ 4) hp
  rw [pk_preW 4 0 _ (by norm_num)] at hscan
  have hsq' : (nfr gT 4 0 (v % 2 ^ 4) * nfr gT 10 4 (v / 2 ^ 4)) *
      (nfr gT 4 0 (v % 2 ^ 4) * nfr gT 10 4 (v / 2 ^ 4)) = 1 := by
    have e : (4 + 10 : ℕ) = 14 := by norm_num
    have h := hsplit
    simp only [e, Nat.zero_add] at h
    rw [← h]; exact hsq
  have := scanC_spec Iv _ rfl hcmT 10 4 (by norm_num) (nfr gT 4 0 (v % 2 ^ 4)) (v % 2 ^ 4) hscan
    (v / 2 ^ 4) hu hsq'
  have e2 : v % 2 ^ 4 + 2 ^ 4 * (v / 2 ^ 4) = v := Nat.mod_add_div v (2 ^ 4)
  rwa [e2] at this

end CFSG.LeanEval.Ore.M3B
