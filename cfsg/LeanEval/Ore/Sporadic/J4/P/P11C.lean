module

public import LeanEval.Ore.Sporadic.J4.Loc.E23Fix
public import CFSG.LocalAnalysis.EvenSporadicStandard.J4Std.Data11
public import Certificates.Kernel.J4Count.Fix11

/-!
# J4-P, `p = 11`: `|C_J(pJ)| ≤ 242`

Same orbit–stabiliser argument as `card_centralizer_x23_le`: `C(pJ)` acts on `Fix_Ω(pJ)`
(`≤ 11` points), the stabiliser of `v` in `C(pJ)` is `C(pJ) ∩ Hj` (`≤ 22`).
-/

public section

namespace CertificateChecks.KernelJ4Count

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ MulAction
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CFSG.EvenSporadicStandard.J4Std.Data11

theorem pJ_mem_H : pJ ∈ H := Hj_le_H pJ_mem

theorem orderOf_pJ : orderOf pJ = 11 := by
  have hM := j4Facts.mat
  have hm := maskData_of_chk Certificates.certificate25131
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact orderOf_eq_prime (pJ_pow hM) (pJ_ne_one hM hm)

theorem card_centralizer_pJ_le :
    Nat.card (Subgroup.centralizer ({pJ} : Set J)) ≤ 242 := by
  classical
  have : Finite J := KernelJ4Hub.finite_J
  set C : Subgroup J := Subgroup.centralizer ({pJ} : Set J) with hC
  have hfixv : pJ • v = v := by
    have : pJ ∈ stabilizer J v := by rw [stabilizer_v]; exact pJ_mem_H
    exact this
  have horb : orbit C v ⊆ {w : Row | w ∈ orbit J v ∧ pJ • w = w} := by
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    have hcc : pJ * c = c * pJ := Five.centJ_iff.1 hc
    refine ⟨⟨c, rfl⟩, ?_⟩
    change pJ • (c • v) = c • v
    rw [smul_smul, hcc, mul_smul, hfixv]
  have hfinF : ({w : Row | w ∈ orbit J v ∧ pJ • w = w}).Finite :=
    (Set.finite_range fun g : J => g • v).subset fun w hw => hw.1
  have hO : (orbit C v).ncard ≤ 11 := by
    refine (Set.ncard_le_ncard horb hfinF).trans ?_
    rw [← Nat.card_coe_set_eq]
    exact card_fix_le_eleven pJ_mem_H orderOf_pJ
  have hS : Nat.card (stabilizer C v) ≤ 22 := by
    have hsub : (C ⊓ Hj).subgroupOf C = stabilizer C v := by
      ext ⟨g, hg⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_stabilizer_iff]
      rw [← H_eq_Hj', ← stabilizer_v]
      exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
    rw [← hsub, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : C ⊓ Hj ≤ C)).toEquiv]
    exact Cent11.card_centralizer_H_eleven_le pJ pJ_mem orderOf_pJ
  have h1 := Subgroup.card_mul_index (stabilizer C v)
  rw [index_stabilizer] at h1
  rw [← h1]
  calc Nat.card (stabilizer C v) * (orbit C v).ncard ≤ 22 * 11 := Nat.mul_le_mul hS hO
    _ = 242 := rfl

end CertificateChecks.KernelJ4Count
