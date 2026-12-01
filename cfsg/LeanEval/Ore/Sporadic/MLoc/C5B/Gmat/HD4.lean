module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.HD2
public import LeanEval.Ore.Sporadic.MLoc.C5B.Id.Id1
public import LeanEval.Ore.Sporadic.MLoc.C5B.Isol

/-!
# 5-part isolation in `Gmat`: `5^4 ∣ |C(z) ∩ C(v')|` and `5^6 ∣ |C(z) ∩ C(v'')|`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Inst CFSG.LeanEval.Ore.M.C5B.Id

set_option maxRecDepth 100000

/-- generic isolation in `Gmat` -/
theorem iso_gen {m : ℕ} (u : Fin m → Fin 6 → ℕ)
    (hker : ∀ d : Fin m → Fin 5, (∀ j : Fin 6, (∑ k, (d k : ℕ) * u k j) % 5 = 0) → d = 0)
    (f : HG) (F : List (List ℕ)) (c : Fin 6 → ℕ)
    (hf : ∀ i, f * DG.q i * f⁻¹ = DG.z ^ c i * Pp DG.q (Amat F i)) (hf5 : f ^ 5 = 1)
    (hFne : ∃ v, Norm v ∧ mv F v ≠ v) (x : Gmat)
    (hx_cq : ∀ k, Ppg (u k) * x = x * Ppg (u k)) (hx_z : gz * x = x * gz)
    (hx_f : (f : Gmat) * x = x * f) :
    5 ^ (m + 2) ∣ Nat.card ↥(Subgroup.centralizer {gz} ⊓ Subgroup.centralizer {x}) := by
  let H : Subgroup HG := (Subgroup.centralizer ({x} : Set Gmat)).comap HG.subtype
  have hcq : ∀ k, Pp DG.q (u k) = DG.z ^ (fun _ : Fin m => 0) k * Pp DG.q (u k) := by
    intro k; simp
  have h1 : ∀ k, Pp DG.q (u k) ∈ H := by
    intro k
    show ((Pp DG.q (u k) : HG) : Gmat) ∈ Subgroup.centralizer ({x} : Set Gmat)
    rw [coe_Pp]
    exact Subgroup.mem_centralizer_iff.2 (by rintro _ rfl; exact (hx_cq k).symm)
  have h2 : DG.z ∈ H := by
    show ((zG : HG) : Gmat) ∈ Subgroup.centralizer ({x} : Set Gmat)
    exact Subgroup.mem_centralizer_iff.2 (by rintro _ rfl; exact hx_z.symm)
  have h3 : f ∈ H := Subgroup.mem_centralizer_iff.2 (by rintro _ rfl; exact hx_f.symm)
  have hd := five_pow_dvd_isol DG (fun k => Pp DG.q (u k)) (fun _ => 0) u hcq f F c hf hf5 hω_G hker hFne H h1 h2 h3
  have hmap : Nat.card (H.map HG.subtype) = Nat.card H :=
    Subgroup.card_map_of_injective (Subgroup.subtype_injective HG)
  have hEq : H.map HG.subtype = Subgroup.centralizer {gz} ⊓ Subgroup.centralizer {x} := by
    have := Subgroup.map_comap_eq HG.subtype (Subgroup.centralizer ({x} : Set Gmat))
    rw [Subgroup.range_subtype] at this
    rw [this]
    rfl
  rw [← hEq, hmap]
  exact hd

@[expose] def F1c : List ℕ := [1, 3, 3, 0, 3, 1, 3, 3, 0, 3]

@[expose] def F2c : List ℕ := [0, 3, 1, 2, 1, 0, 3, 1, 2, 1]

@[expose] noncomputable def f1G : HG := wordElt aG bG F1c

@[expose] noncomputable def f2G : HG := wordElt aG bG F2c

theorem f1_eq : (f1G : Gmat) = gw c5_f1 := by
  show ((wordElt aG bG F1c : HG) : Gmat) = _
  rw [coe_wordElt]
  have h4 := f1w4_2; have s1 := f1w1_s; have s2 := f1w2_s; have s3 := f1w3_s; have s4 := f1w4_s
  rw [pow_two] at h4
  rw [← h4, ← s4, ← s3, ← s2, ← s1]
  simp only [wlist, F1c, List.map_cons, List.map_nil, letW, prodG_cons, prodG_nil, mul_one, mul_assoc]
  rfl

theorem f2_eq : (f2G : Gmat) = gw c5_f2 := by
  show ((wordElt aG bG F2c : HG) : Gmat) = _
  rw [coe_wordElt]
  have h4 := f2w4_2; have s1 := f2w1_s; have s2 := f2w2_s; have s3 := f2w3_s; have s4 := f2w4_s
  rw [pow_two] at h4
  rw [← h4, ← s4, ← s3, ← s2, ← s1]
  simp only [wlist, F2c, List.map_cons, List.map_nil, letW, prodG_cons, prodG_nil, mul_one, mul_assoc]
  rfl

theorem Act_f1 : Act DG f1G (wordMat MA MAi MB MBi F1c) :=
  Act_word DG aG bG MA MAi MB MBi Act_a Act_b MAi_ok MBi_ok F1c

theorem Act_f2 : Act DG f2G (wordMat MA MAi MB MBi F2c) :=
  Act_word DG aG bG MA MAi MB MBi Act_a Act_b MAi_ok MBi_ok F2c

theorem f1_five' : f1G ^ 5 = 1 := by
  apply Subtype.ext
  show (f1G : Gmat) ^ 5 = 1
  rw [f1_eq]; exact f1_five

theorem f2_five' : f2G ^ 5 = 1 := by
  apply Subtype.ext
  show (f2G : Gmat) ^ 5 = 1
  rw [f2_eq]; exact f2_five

theorem hFne1 : ∃ v, Norm v ∧ mv (wordMat MA MAi MB MBi F1c) v ≠ v :=
  ⟨[1, 0, 0, 0, 0, 0], by decide, by decide +kernel⟩

theorem hFne2 : ∃ v, Norm v ∧ mv (wordMat MA MAi MB MBi F2c) v ≠ v :=
  ⟨[1, 0, 0, 0, 0, 0], by decide, by decide +kernel⟩

@[expose] def uvp : Fin 2 → Fin 6 → ℕ := ![![2, 0, 3, 1, 1, 0], ![4, 3, 2, 0, 0, 1]]

@[expose] def uvpp : Fin 4 → Fin 6 → ℕ :=
  ![![2, 2, 1, 0, 0, 0], ![1, 3, 0, 1, 0, 0], ![1, 0, 0, 0, 1, 0], ![4, 1, 0, 0, 0, 1]]

theorem hker_vp : ∀ d : Fin 2 → Fin 5, (∀ j : Fin 6, (∑ k, (d k : ℕ) * uvp k j) % 5 = 0) → d = 0 := by
  decide +kernel

theorem hker_vpp : ∀ d : Fin 4 → Fin 5, (∀ j : Fin 6, (∑ k, (d k : ℕ) * uvpp k j) % 5 = 0) → d = 0 := by
  decide +kernel

theorem Ppg_vp0 : Ppg (uvp 0) = gw c5_cq_vp_0 := by
  rw [cq_vp_0_eq]; simp [uvp, Ppg, gq, qWf]; rfl

theorem Ppg_vp1 : Ppg (uvp 1) = gw c5_cq_vp_1 := by
  rw [cq_vp_1_eq]; simp [uvp, Ppg, gq, qWf]; rfl

theorem Ppg_vpp0 : Ppg (uvpp 0) = gw c5_cq_vpp_0 := by
  rw [cq_vpp_0_eq]; simp [uvpp, Ppg, gq, qWf]; rfl

theorem Ppg_vpp1 : Ppg (uvpp 1) = gw c5_cq_vpp_1 := by
  rw [cq_vpp_1_eq]; simp [uvpp, Ppg, gq, qWf]; rfl

theorem Ppg_vpp2 : Ppg (uvpp 2) = gw c5_cq_vpp_2 := by
  rw [cq_vpp_2_eq]; simp [uvpp, Ppg, gq, qWf]; rfl

theorem Ppg_vpp3 : Ppg (uvpp 3) = gw c5_cq_vpp_3 := by
  rw [cq_vpp_3_eq]; simp [uvpp, Ppg, gq, qWf]; rfl

theorem gw_vpp : gw c5_vpp = prodG (wlist [3, 3, 1, 3, 3, 1, 3, 3, 1]) := by
  have h3 := g3_3; have e := g3_eq; have b := b2_eq
  rw [← h3, pow_three', ← e, ← b]
  simp only [wlist, List.map_cons, List.map_nil, letW, prodG_cons, prodG_nil, mul_one, mul_assoc]
  rfl

/-- `5^4 ∣ |C(z) ∩ C(v')|` -/
theorem iso_vp : 5 ^ 4 ∣ Nat.card ↥(Subgroup.centralizer {gz} ⊓ Subgroup.centralizer {gw c5_vp}) := by
  obtain ⟨c, hf⟩ := conj_of_Act DG Act_f1
  refine iso_gen uvp hker_vp f1G _ c hf f1_five' hFne1 (gw c5_vp) ?_ ?_ ?_
  · intro k; fin_cases k
    · show Ppg (uvp 0) * _ = _ * Ppg (uvp 0)
      rw [Ppg_vp0]; exact cq_vp_0_comm
    · show Ppg (uvp 1) * _ = _ * Ppg (uvp 1)
      rw [Ppg_vp1]; exact cq_vp_1_comm
  · show gz * gw xvpW = gw xvpW * gz
    rw [gw_xvp]; exact gz_comm_word _
  · rw [f1_eq]; exact f1_vp_comm

/-- `5^6 ∣ |C(z) ∩ C(v'')|` -/
theorem iso_vpp : 5 ^ 6 ∣ Nat.card ↥(Subgroup.centralizer {gz} ⊓ Subgroup.centralizer {gw c5_vpp}) := by
  obtain ⟨c, hf⟩ := conj_of_Act DG Act_f2
  refine iso_gen uvpp hker_vpp f2G _ c hf f2_five' hFne2 (gw c5_vpp) ?_ ?_ ?_
  · intro k; fin_cases k
    · show Ppg (uvpp 0) * _ = _ * Ppg (uvpp 0)
      rw [Ppg_vpp0]; exact cq_vpp_0_comm
    · show Ppg (uvpp 1) * _ = _ * Ppg (uvpp 1)
      rw [Ppg_vpp1]; exact cq_vpp_1_comm
    · show Ppg (uvpp 2) * _ = _ * Ppg (uvpp 2)
      rw [Ppg_vpp2]; exact cq_vpp_2_comm
    · show Ppg (uvpp 3) * _ = _ * Ppg (uvpp 3)
      rw [Ppg_vpp3]; exact cq_vpp_3_comm
  · rw [gw_vpp]; exact gz_comm_word _
  · rw [f2_eq]; exact f2_vpp_comm

end CFSG.LeanEval.Ore.M.C5B.Gmat
