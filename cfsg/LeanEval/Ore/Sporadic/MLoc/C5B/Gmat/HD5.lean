module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.HD4
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.Id10

/-!
# 5-part isolation inside `C(z)`, and for the other two involutions of the Klein four-group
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

theorem card_cent_conj {H : Type*} [Group H] (g x : H) :
    Nat.card (Subgroup.centralizer ({g * x * g⁻¹} : Set H)) = Nat.card (Subgroup.centralizer ({x} : Set H)) := by
  refine Nat.card_congr
    { toFun := fun y => ⟨g⁻¹ * y.1 * g, ?_⟩
      invFun := fun y => ⟨g * y.1 * g⁻¹, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := Subgroup.mem_centralizer_iff.1 y.2 (g * x * g⁻¹) rfl
    refine Subgroup.mem_centralizer_iff.2 ?_
    intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    calc x * (g⁻¹ * y.1 * g) = g⁻¹ * ((g * x * g⁻¹) * y.1) * g := by group
      _ = g⁻¹ * (y.1 * (g * x * g⁻¹)) * g := by rw [h]
      _ = g⁻¹ * y.1 * g * x := by group
  · have h := Subgroup.mem_centralizer_iff.1 y.2 x rfl
    refine Subgroup.mem_centralizer_iff.2 ?_
    intro t ht
    rw [Set.mem_singleton_iff.1 ht]
    calc g * x * g⁻¹ * (g * y.1 * g⁻¹) = g * (x * y.1) * g⁻¹ := by group
      _ = g * (y.1 * x) * g⁻¹ := by rw [h]
      _ = g * y.1 * g⁻¹ * (g * x * g⁻¹) := by group
  · intro y; apply Subtype.ext; show g * (g⁻¹ * y.1 * g) * g⁻¹ = y.1; group
  · intro y; apply Subtype.ext; show g⁻¹ * (g * y.1 * g⁻¹) * g = y.1; group

/-- cardinal of the centraliser of `x` in `C(z)` against the intersection in `Gmat` -/
theorem card_HG_cent (x : HG) :
    Nat.card (Subgroup.centralizer ({x} : Set HG)) =
      Nat.card ↥(Subgroup.centralizer {gz} ⊓ Subgroup.centralizer {(x : Gmat)}) := by
  have hc : (Subgroup.centralizer ({(x : Gmat)} : Set Gmat)).comap HG.subtype = Subgroup.centralizer ({x} : Set HG) := by
    ext y
    constructor
    · intro h
      have h' := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_comap.1 h) (x : Gmat) rfl
      refine Subgroup.mem_centralizer_iff.2 ?_
      intro t ht
      rw [Set.mem_singleton_iff.1 ht]
      exact Subtype.ext h'
    · intro h
      have h' := Subgroup.mem_centralizer_iff.1 h x rfl
      refine Subgroup.mem_comap.2 (Subgroup.mem_centralizer_iff.2 ?_)
      intro t ht
      rw [Set.mem_singleton_iff.1 ht]
      exact congrArg Subtype.val h'
  have hmap : Nat.card ((Subgroup.centralizer ({(x : Gmat)} : Set Gmat)).comap HG.subtype |>.map HG.subtype) =
      Nat.card ((Subgroup.centralizer ({(x : Gmat)} : Set Gmat)).comap HG.subtype) :=
    Subgroup.card_map_of_injective (Subgroup.subtype_injective HG)
  have hEq : ((Subgroup.centralizer ({(x : Gmat)} : Set Gmat)).comap HG.subtype).map HG.subtype =
      Subgroup.centralizer {gz} ⊓ Subgroup.centralizer {(x : Gmat)} := by
    have := Subgroup.map_comap_eq HG.subtype (Subgroup.centralizer ({(x : Gmat)} : Set Gmat))
    rw [Subgroup.range_subtype] at this
    rw [this]
    rfl
  rw [← hc, ← hmap, hEq]

theorem gz_comm_vp : gz * gw c5_vp = gw c5_vp * gz := by
  show gz * gw xvpW = gw xvpW * gz
  rw [gw_xvp]; exact gz_comm_word _

theorem gz_comm_v2 : gz * gw c5_v2 = gw c5_v2 * gz := by
  show gz * gw xv2W = gw xv2W * gz
  rw [gw_xv2]; exact gz_comm_word _

theorem gz_comm_v12 : gz * gw c5_v12 = gw c5_v12 * gz := by
  show gz * gw xv12W = gw xv12W * gz
  rw [gw_xv12]; exact gz_comm_word _

theorem gz_comm_vpp : gz * gw c5_vpp = gw c5_vpp * gz := by
  rw [gw_vpp]; exact gz_comm_word _

/-- `v'` as an element of `C(z)` -/
@[expose] noncomputable def xvpG : HG := ⟨gw c5_vp, mem_HG gz_comm_vp⟩

@[expose] noncomputable def xv2G : HG := ⟨gw c5_v2, mem_HG gz_comm_v2⟩

@[expose] noncomputable def xv12G : HG := ⟨gw c5_v12, mem_HG gz_comm_v12⟩

/-- `v''` as an element of `C(z)` -/
@[expose] noncomputable def xvppG : HG := ⟨gw c5_vpp, mem_HG gz_comm_vpp⟩

/-- `5^4 ∣ |C_{C(z)}(v')|` -/
theorem iso_vp_G : 5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({xvpG} : Set HG)) := by
  rw [card_HG_cent]; exact iso_vp

/-- `5^6 ∣ |C_{C(z)}(v'')|` -/
theorem iso_vpp_G : 5 ^ 6 ∣ Nat.card (Subgroup.centralizer ({xvppG} : Set HG)) := by
  rw [card_HG_cent]; exact iso_vpp

/-- the inverse of a letter code word -/
@[expose] def invW (c : List ℕ) : List ℕ := (c.reverse).map (fun s => s ^^^ 1)

theorem letW_inv (s : ℕ) (hs : s < 4) : gw (letW s) * gw (letW (s ^^^ 1)) = 1 := by
  have h1 := hai; have h2 := hia; have h3 := hbi; have h4 := hib
  simp only [prodG_cons, prodG_nil, mul_one] at h1 h2 h3 h4
  interval_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem prod_invW (c : List ℕ) (hc : ∀ s ∈ c, s < 4) :
    prodG (wlist c) * prodG (wlist (invW c)) = 1 := by
  induction c with
  | nil => simp [wlist, invW]
  | cons s t ih =>
    have hs : s < 4 := hc s (by simp)
    have ht : ∀ x ∈ t, x < 4 := fun x hx => hc x (by simp [hx])
    have e : wlist (invW (s :: t)) = wlist (invW t) ++ [letW (s ^^^ 1)] := by
      simp [invW, wlist, List.reverse_cons]
    rw [e, prodG_append]
    simp only [wlist, List.map_cons, prodG_cons, prodG_nil, mul_one] at ih ⊢
    calc gw (letW s) * prodG (List.map letW t) * (prodG (List.map letW (invW t)) * gw (letW (s ^^^ 1)))
        = gw (letW s) * (prodG (List.map letW t) * prodG (List.map letW (invW t))) * gw (letW (s ^^^ 1)) := by
          simp only [mul_assoc]
      _ = 1 := by rw [ih ht, mul_one]; exact letW_inv s hs

theorem invW_eq (c : List ℕ) (hc : ∀ s ∈ c, s < 4) :
    prodG (wlist (invW c)) = (prodG (wlist c))⁻¹ := eq_inv_of_mul_eq_one_right (prod_invW c hc)

@[expose] def cw_v2 : List ℕ := [3, 3, 1, 3, 1, 3, 1]

theorem xv2G_conj : xv2G = wordElt aG bG cw_v2 * xvpG * (wordElt aG bG cw_v2)⁻¹ := by
  have hc : ∀ s ∈ cw_v2, s < 4 := by decide
  apply Subtype.ext
  have h : prodG (wlist cw_v2 ++ [xvpW] ++ wlist (invW cw_v2)) = prodG [xv2W] := hconj_v2
  simp only [prodG_append, prodG_cons, prodG_nil, mul_one] at h
  show gw c5_v2 = _
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_wordElt]
  show gw xv2W = _
  rw [← h, invW_eq _ hc]
  rfl

/-- `5^4 ∣ |C_{C(z)}(v2)` -/
theorem iso_v2_G : 5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({xv2G} : Set HG)) := by
  rw [xv2G_conj, card_cent_conj]; exact iso_vp_G

@[expose] def cw_v12 : List ℕ := [0, 3, 3, 3, 1, 2, 0]

theorem xv12G_conj : xv12G = wordElt aG bG cw_v12 * xvpG * (wordElt aG bG cw_v12)⁻¹ := by
  have hc : ∀ s ∈ cw_v12, s < 4 := by decide
  apply Subtype.ext
  have h : prodG (wlist cw_v12 ++ [xvpW] ++ wlist (invW cw_v12)) = prodG [xv12W] := hconj_v12
  simp only [prodG_append, prodG_cons, prodG_nil, mul_one] at h
  show gw c5_v12 = _
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_wordElt]
  show gw xv12W = _
  rw [← h, invW_eq _ hc]
  rfl

/-- `5^4 ∣ |C_{C(z)}(v12)` -/
theorem iso_v12_G : 5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({xv12G} : Set HG)) := by
  rw [xv12G_conj, card_cent_conj]; exact iso_vp_G

end CFSG.LeanEval.Ore.M.C5B.Gmat
