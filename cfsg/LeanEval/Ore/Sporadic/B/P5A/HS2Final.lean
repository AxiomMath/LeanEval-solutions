module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Facts
public import LeanEval.Ore.Sporadic.B.P5A.HS2Grp
public import CFSG.RankThree.Native.HSMcLAut

/-!
# The outer-coset class cover of `hs100R` (`HS:2` on 100 points)

`hs100R_outer_cover` : there are eight representatives (classes 2c 2d 4d 4e 4f 8c 8d 14a) in
`hs100R \ hs100P`, of orders `2,2,4,4,4,8,8,14`, such that every outer element of order prime to
`15` is `hs100R`-conjugate to one of them.  The hypothesis `hT` is the non-conjugacy of the two
order-`20` classes `20c, 20d` (transporter search).
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CertificateChecks.KernelHS100 CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum
  CFSG.KC.Misc.ChainTail CFSG.RankThree.Native CFSG.Monster.B.Co2.Native CFSG.Monster.B.Co2
  CFSG.Monster.B.Mathieu CFSG.Certificates.Native CFSG.KC.BfsPin

theorem nc_of_fix {X Y e : ℕ} (hX : permB 100 7 X = true) (hY : permB 100 7 Y = true)
    (h : fixK (ppow 100 7 (mask 7) (pidn 100 7) X e) ≠ fixK (ppow 100 7 (mask 7) (pidn 100 7) Y e)) :
    ∀ c : Equiv.Perm (Fin 100), c * pperm X * c⁻¹ ≠ pperm Y := by
  intro c hc
  apply h
  rw [← fixCount_pow hX e, ← fixCount_pow hY e]
  exact (fixCount_conj c _ _ hc e).symm

/-- the `k`-th packed representative -/
@[expose] def Xk (k : Fin 18) : ℕ := Xtab.getD k 0

theorem Xk_perm (k : Fin 18) : permB 100 7 (Xk k) = true :=
  List.all_eq_true.1 Xtab_perm k (List.mem_range.2 k.2)

theorem Xk_sift (k : Fin 18) : siftUX (Xk k) = true :=
  List.all_eq_true.1 Xtab_sift k (List.mem_range.2 k.2)

theorem Xk_mem (k : Fin 18) : pperm (Xk k) ∈ hs100R ∧ pperm (Xk k) ∉ hs100P :=
  outer_mem (Xk_perm k) (Xk_sift k)

theorem Xk_order (k : Fin 18) : orderOf (pperm (Xk k)) = ordTab.getD k 0 := by
  have h := List.all_eq_true.1 Xtab_ord k (List.mem_range.2 k.2)
  have hp := List.all_eq_true.1 ordTab_primes k (List.mem_range.2 k.2)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hpos : 0 < ordTab.getD k 0 := by
    have : ∀ j < 18, 0 < ordTab.getD j 0 := by decide +kernel
    exact this k k.2
  refine orderOf_pperm (Xk_perm k) hpos h.1 (primeTab.getD k []) (by simpa using hp) h.2

theorem Xk_cent (k : Fin 18) :
    Nat.card (Subgroup.centralizer {pperm (Xk k)} ⊓ hs100P : Subgroup (Equiv.Perm (Fin 100))) ≤
      centTab.getD k 1 := by
  fin_cases k
  · exact cent_o2c
  · exact cent_o2d
  · exact cent_o4d
  · exact cent_o4e
  · exact cent_o4f
  · exact cent_o6c
  · exact cent_o6d
  · exact cent_o6e
  · exact cent_o8c
  · exact cent_o8d
  · exact cent_o10c
  · exact cent_o10d
  · exact cent_o12b
  · exact cent_o14a
  · exact cent_o20b
  · exact cent_o20c
  · exact cent_o20d
  · exact cent_o30a

theorem Xk_nc_lt {j k : Fin 18} (hjk : j < k) (hT : ∀ c ∈ hs100R,
    c * pperm (Xk 15) * c⁻¹ ≠ pperm (Xk 16)) :
    ∀ c ∈ hs100R, c * pperm (Xk j) * c⁻¹ ≠ pperm (Xk k) := by
  by_cases h1516 : (j : ℕ) = 15 ∧ (k : ℕ) = 16
  · have hj : j = 15 := Fin.ext h1516.1
    have hk : k = 16 := Fin.ext h1516.2
    subst hj; subst hk
    exact hT
  · have hcov := List.all_eq_true.1 fixTrip_cover j (List.mem_range.2 j.2)
    have hcov2 := List.all_eq_true.1 hcov k (List.mem_range.2 k.2)
    have hj' : (j : ℕ) < (k : ℕ) := hjk
    have hdj : decide ((j : ℕ) < (k : ℕ)) = true := decide_eq_true hj'
    have hb : (decide ((j : ℕ) = 15) && decide ((k : ℕ) = 16)) = false := by
      by_cases a : (j : ℕ) = 15 <;> by_cases b : (k : ℕ) = 16 <;> simp_all
    rw [hdj, hb] at hcov2
    simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq] at hcov2
    obtain ⟨t, ht, ht1, ht2⟩ := hcov2
    have hne := List.all_eq_true.1 fixTrip_ne t ht
    rw [Bool.not_eq_true'] at hne
    have hne' : fixK (ppow 100 7 (mask 7) (pidn 100 7) (Xtab.getD t.1 0) t.2.2) ≠
        fixK (ppow 100 7 (mask 7) (pidn 100 7) (Xtab.getD t.2.1 0) t.2.2) := by
      intro h
      have : Nat.beq _ _ = true := Nat.beq_eq.mpr h
      rw [this] at hne
      exact absurd hne (by simp)
    rw [ht1, ht2] at hne'
    exact fun c _ => nc_of_fix (Xk_perm j) (Xk_perm k) hne' c

theorem Xk_nc {j k : Fin 18} (hjk : j ≠ k) (hT : ∀ c ∈ hs100R,
    c * pperm (Xk 15) * c⁻¹ ≠ pperm (Xk 16)) :
    ∀ c ∈ hs100R, c * pperm (Xk j) * c⁻¹ ≠ pperm (Xk k) := by
  rcases lt_or_gt_of_ne hjk with h | h
  · exact Xk_nc_lt h hT
  · intro c hcR hc
    apply Xk_nc_lt h hT c⁻¹ (Subgroup.inv_mem _ hcR)
    rw [← hc]; group

end CFSG.LeanEval.Ore.P5A
