module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcSyl

/-!
# M-3B P9 (Sylow-2 data): the scan over all `2^14` normal forms of `T̄`

`scanC` walks the binary tree of normal forms `c_j^{b_j} ⋯` in the kernel and checks: every normal
form that squares to `1` is the identity or its bit vector lies in the list `Iv`.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

@[expose] def scanC (cm Iv : List ℕ) (idm : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, pre, v => if mmA 128 3 12 pre 12 pre == idm then (decide (v = 0) || Iv.contains v) else true
  | r + 1, j, pre, v =>
    scanC cm Iv idm r (j + 1) pre v &&
      scanC cm Iv idm r (j + 1) (mmA 128 3 12 pre 12 (cm.getD j 0)) (v + 2 ^ j)

theorem nfr_split (c : ℕ → GL (Fin 12) (ZMod 3)) :
    ∀ d1 d2 k v, nfr c (d1 + d2) k v = nfr c d1 k (v % 2 ^ d1) * nfr c d2 (k + d1) (v / 2 ^ d1)
  | 0, d2, k, v => by simp [nfr]
  | d1 + 1, d2, k, v => by
    have ih := nfr_split c d1 d2 (k + 1) (v / 2)
    have e1 : d1 + 1 + d2 = (d1 + d2) + 1 := by omega
    have e2 : (v % 2 ^ (d1 + 1)) % 2 = v % 2 := by
      rw [pow_succ]; exact Nat.mod_mod_of_dvd _ (dvd_mul_left 2 _)
    have e3 : (v % 2 ^ (d1 + 1)) / 2 = (v / 2) % 2 ^ d1 := by
      rw [pow_succ, mul_comm, Nat.mod_mul_right_div_self]
    have e4 : v / 2 ^ (d1 + 1) = (v / 2) / 2 ^ d1 := by
      rw [pow_succ, mul_comm, Nat.div_div_eq_div_mul]
    have e5 : k + (d1 + 1) = (k + 1) + d1 := by omega
    rw [e1]
    simp only [nfr]
    rw [e2, e3, e4, e5, ih, mul_assoc]

/-- digit word of a number -/
@[expose] def preW : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | d + 1, k, v => (if v % 2 = 1 then [2 * k] else []) ++ preW d (k + 1) (v / 2)

theorem evalW_preW : ∀ d k v, evalW gT (preW d k v) = nfr gT d k v
  | 0, k, v => by simp [preW, nfr, evalW_nil]
  | d + 1, k, v => by
    simp only [preW, nfr]
    rw [evalW_append, evalW_preW d (k + 1) (v / 2)]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · simp [h]; exact evalW_nil gT
    · simp only [h, if_true, pow_one]
      rw [evalW_cons, evalW_nil]
      simp [Nat.mul_mod_right, Nat.mul_div_cancel_left]

theorem mmA_cM (A B : GL (Fin 12) (ZMod 3)) :
    mmA 128 3 12 (cM 128 (A : Matrix (Fin 12) (Fin 12) (ZMod 3))) 12
      (cM 128 (B : Matrix (Fin 12) (Fin 12) (ZMod 3))) =
    cM 128 ((A * B : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  rw [mmA_spec 128 (by norm_num) (by norm_num), Units.val_mul]

theorem scanC_spec (Iv : List ℕ) (idm : ℕ)
    (hid : idm = cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3)))
    (hcm : ∀ j < 14, letMT.getD j 0 = cM 128 ((gT j : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3))) :
    ∀ r j, j + r ≤ 14 → ∀ (P : GL (Fin 12) (ZMod 3)) (v : ℕ),
      scanC letMT Iv idm r j (cM 128 (P : Matrix (Fin 12) (Fin 12) (ZMod 3))) v = true →
      ∀ u < 2 ^ r, (P * nfr gT r j u) * (P * nfr gT r j u) = 1 →
        (v + 2 ^ j * u = 0 ∨ v + 2 ^ j * u ∈ Iv)
  | 0, j, _, P, v, h, u, hu, hsq => by
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    simp only [nfr, mul_one] at hsq
    simp only [scanC] at h
    have e : (mmA 128 3 12 (cM 128 (P : Matrix (Fin 12) (Fin 12) (ZMod 3))) 12
        (cM 128 (P : Matrix (Fin 12) (Fin 12) (ZMod 3))) == idm) = true := by
      rw [mmA_cM, hsq, hid]
      simp
    rw [if_pos e] at h
    simp only [Nat.mul_zero, Nat.add_zero]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (List.contains_iff_mem.1 h)
  | r + 1, j, hj, P, v, h, u, hu, hsq => by
    simp only [scanC, Bool.and_eq_true] at h
    obtain ⟨h0, h1⟩ := h
    rcases Nat.mod_two_eq_zero_or_one u with hb | hb
    · -- bit 0
      have hu' : u / 2 < 2 ^ r := by omega
      have e : nfr gT (r + 1) j u = nfr gT r (j + 1) (u / 2) := by
        simp [nfr, hb]
      rw [e] at hsq
      have := scanC_spec Iv idm hid hcm r (j + 1) (by omega) P v h0 (u / 2) hu' hsq
      have e2 : 2 ^ (j + 1) * (u / 2) = 2 ^ j * u := by
        rw [pow_succ]; have : u = 2 * (u / 2) := by omega
        calc 2 ^ j * 2 * (u / 2) = 2 ^ j * (2 * (u / 2)) := by ring
          _ = 2 ^ j * u := by rw [← this]
      rwa [e2] at this
    · -- bit 1
      have hu' : u / 2 < 2 ^ r := by omega
      have e : nfr gT (r + 1) j u = gT j * nfr gT r (j + 1) (u / 2) := by
        simp [nfr, hb]
      rw [e] at hsq
      have hm : mmA 128 3 12 (cM 128 (P : Matrix (Fin 12) (Fin 12) (ZMod 3))) 12 (letMT.getD j 0)
          = cM 128 ((P * gT j : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
        rw [hcm j (by omega), mmA_cM]
      rw [hm] at h1
      have hh : (P * gT j) * nfr gT r (j + 1) (u / 2) = P * (gT j * nfr gT r (j + 1) (u / 2)) :=
        mul_assoc _ _ _
      have hsq' : ((P * gT j) * nfr gT r (j + 1) (u / 2)) * ((P * gT j) * nfr gT r (j + 1) (u / 2)) = 1 := by
        rw [hh]; exact hsq
      have := scanC_spec Iv idm hid hcm r (j + 1) (by omega) (P * gT j) (v + 2 ^ j) h1 (u / 2) hu' hsq'
      have e2 : v + 2 ^ j + 2 ^ (j + 1) * (u / 2) = v + 2 ^ j * u := by
        rw [pow_succ]; have : u = 1 + 2 * (u / 2) := by omega
        calc v + 2 ^ j + 2 ^ j * 2 * (u / 2) = v + 2 ^ j * (1 + 2 * (u / 2)) := by ring
          _ = v + 2 ^ j * u := by rw [← this]
      rwa [e2] at this

end CFSG.LeanEval.Ore.M3B
