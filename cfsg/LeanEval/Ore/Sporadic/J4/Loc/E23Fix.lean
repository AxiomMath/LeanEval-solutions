module

public import LeanEval.Ore.Sporadic.J4.Loc.E23Hj
public import Certificates.Kernel.J4Count.Fix11

/-!
# Fixed points of `x23` on `Ω`: `|Fix_Ω(x23)| ≤ 3`

Same pattern as `Fix11` (the order-11 case): a prime `p = 23` can fix points only in the Hj-orbits whose
stabiliser order is divisible by 23 (sizes `1` and `82575360`, stabiliser `6072 = 2^3·3·11·23`); on the second
orbit Sylow gives `Fix · 6072 ≤ |C_H(x)| · 22 · 24`.
-/

public section

namespace CertificateChecks.KernelJ4Count

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier CFSG.Sporadic.GLQ MulAction
open CFSG.KC.J4Slp CFSG.KS.SporSch.J4B CFSG.KC.J4Q CFSG.KD.J4Q
open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CertificateChecks.KernelSporSch
open CFSG.LeanEval.Ore.J4Loc

theorem twentythree_sizes : ∀ s ∈ L7, 23 ∣ 501397585920 / s → s = 1 ∨ s = 82575360 := by
  decide +kernel

theorem idx_le23 : ∀ d ∈ Nat.divisors 6072, d % 23 = 1 → d ≤ 24 := by decide +kernel

theorem x23_mem_H : x23 ∈ H := Hj_le_H x23_mem_Hj

theorem fix_cases23 {h : J} (hh : h ∈ H) (ho : orderOf h = 23) {w : Row} (hw : w ∈ orbit J v)
    (hf : h • w = w) : w = v ∨ (orbit H w).ncard = 82575360 := by
  have hs := ncard_orbit_mem hw
  have hst := stab_mul_sz w
  have h23 : 23 ∣ Nat.card (stabilizer H w) := by
    have hm : (⟨h, hh⟩ : H) ∈ stabilizer H w := hf
    have := Subgroup.orderOf_dvd_natCard (stabilizer H w) hm
    rwa [← Subgroup.orderOf_coe, Subgroup.coe_mk, ho] at this
  have hdiv : Nat.card (stabilizer H w) = 501397585920 / (orbit H w).ncard :=
    (Nat.div_eq_of_eq_mul_left (L7_pos _ hs) hst.symm).symm
  rcases twentythree_sizes _ hs (hdiv ▸ h23) with e | e
  · left
    have h0 : (orbit H v).ncard = 1 := by
      rw [← qv_zero]
      exact sz_zero
    obtain ⟨g, rfl⟩ := mem_orbit_of_ncard (mem_orbit_self v) hw (e.trans h0.symm)
    have hg : (g : J) ∈ stabilizer J v := by
      rw [stabilizer_v]
      exact g.2
    exact hg
  · exact Or.inr e

theorem card_centralizer_H_x23 :
    Nat.card (Subgroup.centralizer ({⟨x23, x23_mem_H⟩} : Set H)) ≤ 23 := by
  have hmap : (Subgroup.centralizer ({⟨x23, x23_mem_H⟩} : Set H)).map H.subtype =
      Subgroup.centralizer ({x23} : Set J) ⊓ Hj := by
    rw [← H_eq_Hj']
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Five.centJ_iff.2 (Five.coe_comm' ((Five.mem_cent_iff' (G := ↥H)).1 hy)).symm, y.2⟩
    · rintro ⟨hx, hxH⟩
      refine ⟨⟨x, hxH⟩, (Five.mem_cent_iff' (G := ↥H)).2 (Subtype.ext ?_), rfl⟩
      exact (Five.centJ_iff.1 hx).symm
  have key := card_centralizer_x23_Hj_le
  rw [← hmap, Subgroup.card_map_of_injective H.subtype_injective] at key
  exact key

theorem fix_D_le23 {q : Row} (hq : (orbit H q).ncard = 82575360) :
    Nat.card {x : Row // x ∈ orbit H q ∧ x23 • x = x} ≤ 2 := by
  have : Finite H := finite_H
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  set hH : H := ⟨x23, x23_mem_H⟩ with hHdef
  have ho : orderOf hH = 23 := by
    rw [← Subgroup.orderOf_coe]; exact orderOf_x23
  have e := CFSG.Sporadic.J4.Struct.card_fix_orbit_mul (G := H) q hH
  have hst : Nat.card (stabilizer H q) = 6072 := by
    have := stab_mul_sz q
    rw [hq] at this
    omega
  have hC := card_centralizer_H_x23
  have P : Sylow 23 (stabilizer H q) := Classical.arbitrary _
  have h1 := CFSG.Sporadic.J4.Struct.card_orderOf_eq_le (L := stabilizer H q) (p := 23)
    (by rw [hst]; norm_num) P
  obtain ⟨hmod, hdvd⟩ := CFSG.Sporadic.J4.Struct.index_normalizer_spec P
  have hidx : (Subgroup.normalizer (P : Set (stabilizer H q))).index ≤ 24 := by
    have hd : (Subgroup.normalizer (P : Set (stabilizer H q))).index ∣ 6072 :=
      hdvd.trans (hst ▸ Subgroup.index_dvd_card _)
    exact idx_le23 _ (Nat.mem_divisors.2 ⟨hd, by norm_num⟩) hmod
  have hinj : Nat.card {s : H // s ∈ stabilizer H q ∧ IsConj hH s} ≤
      Nat.card {g : stabilizer H q // orderOf g = 23} := by
    refine Nat.card_le_card_of_injective (fun s => ⟨⟨s.1, s.2.1⟩, ?_⟩) ?_
    · rw [← Subgroup.orderOf_coe, Subgroup.coe_mk]
      obtain ⟨c, hc⟩ := isConj_iff.1 s.2.2
      rw [← hc]
      exact (orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective hH).trans ho
    · intro s t hst'
      exact Subtype.ext
        (congrArg (fun g : {g : stabilizer H q // orderOf g = 23} => ((g.1 : H))) hst')
  have hK : Nat.card {s : H // s ∈ stabilizer H q ∧ IsConj hH s} ≤ 528 := by
    calc _ ≤ _ := hinj
      _ ≤ (23 - 1) * (Subgroup.normalizer (P : Set (stabilizer H q))).index := h1
      _ ≤ 22 * 24 := Nat.mul_le_mul_left _ hidx
  have hm := Nat.mul_le_mul hC hK
  have e' : Nat.card {x : Row // x ∈ orbit H q ∧ (hH : J) • x = x} * 6072 =
      Nat.card (Subgroup.centralizer ({hH} : Set H)) *
        Nat.card {s : H // s ∈ stabilizer H q ∧ IsConj hH s} := by
    rw [← hst]
    exact e
  have hfin : Nat.card {x : Row // x ∈ orbit H q ∧ (hH : J) • x = x} * 6072 ≤ 23 * 528 := by
    rw [e']; exact hm
  show Nat.card {x : Row // x ∈ orbit H q ∧ (hH : J) • x = x} ≤ 2
  omega

theorem card_fix_le_x23 :
    Nat.card {w : Row // w ∈ orbit J v ∧ x23 • w = w} ≤ 3 := by
  classical
  have : Finite H := finite_H
  obtain ⟨l, hl, e⟩ := exists_sz (x := 82575360) (by decide)
  have hsub : {w : Row | w ∈ orbit J v ∧ x23 • w = w} ⊆
      {v} ∪ {x | x ∈ orbit H (qv l) ∧ x23 • x = x} := by
    rintro w ⟨hw, hf⟩
    rcases fix_cases23 x23_mem_H orderOf_x23 hw hf with rfl | hs
    · exact Or.inl rfl
    · exact Or.inr ⟨mem_orbit_of_ncard (qv_mem hl) hw (hs.trans e.symm), hf⟩
  have hfin : ({v} ∪ {x | x ∈ orbit H (qv l) ∧ x23 • x = x} : Set Row).Finite :=
    (Set.finite_singleton v).union
      ((Set.finite_range fun g : H => g • qv l).subset fun x hx => hx.1)
  have hD : Nat.card {x : Row // x ∈ orbit H (qv l) ∧ x23 • x = x} ≤ 2 := fix_D_le23 e
  have e1 : Nat.card {w : Row // w ∈ orbit J v ∧ x23 • w = w} =
      ({w : Row | w ∈ orbit J v ∧ x23 • w = w} : Set Row).ncard :=
      Nat.card_coe_set_eq ({w : Row | w ∈ orbit J v ∧ x23 • w = w} : Set Row)
  have e2 : Nat.card {x : Row // x ∈ orbit H (qv l) ∧ x23 • x = x} =
      ({x : Row | x ∈ orbit H (qv l) ∧ x23 • x = x} : Set Row).ncard :=
      Nat.card_coe_set_eq ({x : Row | x ∈ orbit H (qv l) ∧ x23 • x = x} : Set Row)
  rw [e1]
  calc _ ≤ ({v} ∪ {x | x ∈ orbit H (qv l) ∧ x23 • x = x} : Set Row).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ ({v} : Set Row).ncard + ({x | x ∈ orbit H (qv l) ∧ x23 • x = x} : Set Row).ncard :=
        Set.ncard_union_le _ _
    _ ≤ 1 + 2 := by
        rw [Set.ncard_singleton, ← e2]
        omega
    _ = 3 := rfl

theorem card_centralizer_x23_le :
    Nat.card (Subgroup.centralizer ({x23} : Set J)) ≤ 69 := by
  classical
  have : Finite J := KernelJ4Hub.finite_J
  set C : Subgroup J := Subgroup.centralizer ({x23} : Set J) with hC
  have hfixv : x23 • v = v := by
    have : x23 ∈ stabilizer J v := by rw [stabilizer_v]; exact x23_mem_H
    exact this
  have horb : orbit C v ⊆ {w : Row | w ∈ orbit J v ∧ x23 • w = w} := by
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    have hcc : x23 * c = c * x23 := Five.centJ_iff.1 hc
    refine ⟨⟨c, rfl⟩, ?_⟩
    change x23 • (c • v) = c • v
    rw [smul_smul, hcc, mul_smul, hfixv]
  have hfinF : ({w : Row | w ∈ orbit J v ∧ x23 • w = w}).Finite :=
    (Set.finite_range fun g : J => g • v).subset fun w hw => hw.1
  have hO : (orbit C v).ncard ≤ 3 := by
    refine (Set.ncard_le_ncard horb hfinF).trans ?_
    rw [← Nat.card_coe_set_eq]
    exact card_fix_le_x23
  have hS : Nat.card (stabilizer C v) ≤ 23 := by
    have hsub : (C ⊓ Hj).subgroupOf C = stabilizer C v := by
      ext ⟨g, hg⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_stabilizer_iff]
      rw [← H_eq_Hj', ← stabilizer_v]
      exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
    rw [← hsub, Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : C ⊓ Hj ≤ C)).toEquiv]
    exact card_centralizer_x23_Hj_le
  have h1 := Subgroup.card_mul_index (stabilizer C v)
  rw [index_stabilizer] at h1
  rw [← h1]
  calc Nat.card (stabilizer C v) * (orbit C v).ncard ≤ 23 * 3 := Nat.mul_le_mul hS hO
    _ = 69 := rfl

end CertificateChecks.KernelJ4Count
