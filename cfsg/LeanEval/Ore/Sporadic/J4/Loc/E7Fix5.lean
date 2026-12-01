module

public import LeanEval.Ore.Sporadic.J4.Loc.E7Fix4

/-!
# `|C_J(x7)| ≤ 840`
-/

public section

namespace CertificateChecks.KernelJ4Count

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ MulAction
open CFSG.KC.J4Slp CFSG.KS.SporSch.J4B CFSG.KC.J4Q CFSG.KD.J4Q
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.J4Loc CFSG.LeanEval.Ore.Cyclic

theorem fix_D_le7 : Nat.card {x : Row // x ∈ orbit H q0 ∧ x7 • x = x} ≤ 4 := by
  have : Finite H := finite_H
  set hH : H := ⟨x7, x7_mem_H⟩ with hHdef
  have e := CFSG.Sporadic.J4.Struct.card_fix_orbit_mul (G := H) q0 hH
  have hst := card_S0
  have hC := card_centralizer_H_x7
  have hK : Nat.card {s : H // s ∈ stabilizer H q0 ∧ IsConj hH s} * 42 ≤ 33030144 := card_K_mul_le
  have e' : Nat.card {x : Row // x ∈ orbit H q0 ∧ (hH : J) • x = x} * 33030144 =
      Nat.card (Subgroup.centralizer ({hH} : Set H)) *
        Nat.card {s : H // s ∈ stabilizer H q0 ∧ IsConj hH s} := by
    rw [← hst]
    exact e
  have hK' : Nat.card {s : H // s ∈ stabilizer H q0 ∧ IsConj hH s} ≤ 786432 := by omega
  have hm := Nat.mul_le_mul hC hK'
  have hfin : Nat.card {x : Row // x ∈ orbit H q0 ∧ (hH : J) • x = x} * 33030144 ≤ 168 * 786432 := by
    rw [e']; exact hm
  show Nat.card {x : Row // x ∈ orbit H q0 ∧ (hH : J) • x = x} ≤ 4
  omega

theorem card_fix_le_x7 :
    Nat.card {w : Row // w ∈ orbit J v ∧ x7 • w = w} ≤ 5 := by
  classical
  have : Finite H := finite_H
  have hsub : {w : Row | w ∈ orbit J v ∧ x7 • w = w} ⊆
      {v} ∪ {x | x ∈ orbit H q0 ∧ x7 • x = x} := by
    rintro w ⟨hw, hf⟩
    rcases fix_cases7 hw hf with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨mem_orbit_of_ncard q0_mem hw (hs.trans q0_orbit.symm), hf⟩
  have hfin : ({v} ∪ {x | x ∈ orbit H q0 ∧ x7 • x = x} : Set Row).Finite :=
    (Set.finite_singleton v).union
      ((Set.finite_range fun g : H => g • q0).subset fun x hx => hx.1)
  have hD := fix_D_le7
  have e1 : Nat.card {w : Row // w ∈ orbit J v ∧ x7 • w = w} =
      ({w : Row | w ∈ orbit J v ∧ x7 • w = w} : Set Row).ncard :=
      Nat.card_coe_set_eq ({w : Row | w ∈ orbit J v ∧ x7 • w = w} : Set Row)
  have e2 : Nat.card {x : Row // x ∈ orbit H q0 ∧ x7 • x = x} =
      ({x : Row | x ∈ orbit H q0 ∧ x7 • x = x} : Set Row).ncard :=
      Nat.card_coe_set_eq ({x : Row | x ∈ orbit H q0 ∧ x7 • x = x} : Set Row)
  rw [e1]
  calc _ ≤ ({v} ∪ {x | x ∈ orbit H q0 ∧ x7 • x = x} : Set Row).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ ({v} : Set Row).ncard + ({x | x ∈ orbit H q0 ∧ x7 • x = x} : Set Row).ncard :=
        Set.ncard_union_le _ _
    _ ≤ 1 + 4 := by
        rw [Set.ncard_singleton, ← e2]
        omega
    _ = 5 := rfl

theorem card_centralizer_x7_le :
    Nat.card (Subgroup.centralizer ({x7} : Set J)) ≤ 840 := by
  classical
  have : Finite J := KernelJ4Hub.finite_J
  set C : Subgroup J := Subgroup.centralizer ({x7} : Set J) with hC
  have hfixv : x7 • v = v := by
    have : x7 ∈ stabilizer J v := by rw [stabilizer_v]; exact x7_mem_H
    exact this
  have horb : orbit C v ⊆ {w : Row | w ∈ orbit J v ∧ x7 • w = w} := by
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    have hcc : x7 * c = c * x7 := Five.centJ_iff.1 hc
    refine ⟨⟨c, rfl⟩, ?_⟩
    change x7 • (c • v) = c • v
    rw [smul_smul, hcc, mul_smul, hfixv]
  have hfinF : ({w : Row | w ∈ orbit J v ∧ x7 • w = w}).Finite :=
    (Set.finite_range fun g : J => g • v).subset fun w hw => hw.1
  have hO : (orbit C v).ncard ≤ 5 := by
    refine (Set.ncard_le_ncard horb hfinF).trans ?_
    rw [← Nat.card_coe_set_eq]
    exact card_fix_le_x7
  have hS : Nat.card (stabilizer C v) ≤ 168 := by
    have hsub : (C ⊓ Hj).subgroupOf C = stabilizer C v := by
      ext ⟨g, hg⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_stabilizer_iff]
      rw [← H_eq_Hj', ← stabilizer_v]
      exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
    rw [← hsub, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : C ⊓ Hj ≤ C)).toEquiv]
    exact card_centralizer_x7_Hj_le
  have h1 := Subgroup.card_mul_index (stabilizer C v)
  rw [index_stabilizer] at h1
  rw [← h1]
  calc Nat.card (stabilizer C v) * (orbit C v).ncard ≤ 168 * 5 := Nat.mul_le_mul hS hO
    _ = 840 := rfl

end CertificateChecks.KernelJ4Count
