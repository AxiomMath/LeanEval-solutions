module

public import LeanEval.Ore.Sporadic.B5B.Assembly

/-!
# B5B: `7 ∤ |C_B(zFive)|` from `7 ∤ |C(gz) ⊓ C(v″)|`

An element of order 7 of `C_B(zFive)` lifts (`lift_data`) to `ỹ ∈ C(tGmat)` of order 7 with a `Gmat`-conjugate
`X = m ỹ m⁻¹ ∈ C(gz)` and a conjugate `t' = m tGmat m⁻¹ ∈ C(gz)` of `tGmat`; conjugating `t'` to `v″ = gw c5_vpp`
inside `C(gz)` (`twoA_invol_conj_vpp`) carries `X` to an element of order 7 of `C(gz) ⊓ C(v″)`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.Blueprint CFSG.Monster.B
  CFSG.LeanEval.Ore.BM
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat CFSG.LeanEval.Ore.M.L5B
open CFSG.Monster.B.Pinned (zFive)

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

variable [Finite Gmat]

/-- `7 ∤ |C_B(zFive)|`, given `FiveLift` and the centraliser orders in `Gmat`. -/
theorem not_seven_dvd_card_C_B_zFive (hFL : FiveLift)
    (hcardz : Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600)
    (hCw : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) = 6048000)
    (hvp : IsConj (gw Id.c5_vp) xGmat)
    (h7 : ¬ 7 ∣ Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw Id.c5_vpp} : Set Gmat))) :
    ¬ 7 ∣ Nat.card (Subgroup.centralizer ({zFive} : Set NativeSporadic.B)) := by
  intro hdvd
  obtain ⟨m, yt, hyto, hXg, htg⟩ := lift_data hFL (p := 7) (by norm_num) (by norm_num) hdvd
  have htc : (m * tGmat * m⁻¹) ∈ Subgroup.centralizer ({gz} : Set Gmat) :=
    Subgroup.mem_centralizer_iff.2 (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact htg)
  have hto : orderOf (m * tGmat * m⁻¹) = 2 := by
    have := MulEquiv.orderOf_eq (MulAut.conj m) tGmat
    simp only [MulAut.conj_apply] at this
    rw [this]; exact orderOf_tGmat
  have hct : IsConj (m * tGmat * m⁻¹) tGmat := isConj_iff.2 ⟨m⁻¹, by group⟩
  obtain ⟨c0, hc0, hcv⟩ := twoA_invol_conj_vpp hcardz hCw hvp _ htc hto hct
  have hc0z : gz * c0 = c0 * gz := Subgroup.mem_centralizer_iff.1 hc0 gz (Set.mem_singleton _)
  set n : Gmat := c0 * m with hn
  have hnt : n * tGmat * n⁻¹ = gw Id.c5_vpp := by
    rw [← hcv, hn]; group
  set W : Gmat := n * (yt : Gmat) * n⁻¹ with hW
  have hWz : gz * W = W * gz := by
    have e : W = c0 * (m * (yt : Gmat) * m⁻¹) * c0⁻¹ := by rw [hW, hn]; group
    rw [e]
    have h1 : Commute gz c0 := hc0z
    have h2 : Commute gz (m * (yt : Gmat) * m⁻¹) := hXg
    exact ((h1.mul_right h2).mul_right h1.inv_right).eq
  have hyt_t : (yt : Gmat) * tGmat = tGmat * (yt : Gmat) := by
    have := Subgroup.mem_centralizer_iff.1 yt.2 tGmat (Set.mem_singleton _)
    exact this.symm
  have hWv : gw Id.c5_vpp * W = W * gw Id.c5_vpp := by
    rw [← hnt, hW]
    calc n * tGmat * n⁻¹ * (n * (yt : Gmat) * n⁻¹) = n * (tGmat * (yt : Gmat)) * n⁻¹ := by group
      _ = n * ((yt : Gmat) * tGmat) * n⁻¹ := by rw [hyt_t]
      _ = n * (yt : Gmat) * n⁻¹ * (n * tGmat * n⁻¹) := by group
  have hWo : orderOf W = 7 := by
    have := MulEquiv.orderOf_eq (MulAut.conj n) (yt : Gmat)
    simp only [MulAut.conj_apply] at this
    rw [hW, this, Subgroup.orderOf_coe]; exact hyto
  have hmem : W ∈ Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw Id.c5_vpp} : Set Gmat) :=
    ⟨Subgroup.mem_centralizer_iff.2 (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hWz),
     Subgroup.mem_centralizer_iff.2 (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hWv)⟩
  have := Subgroup.orderOf_dvd_natCard _ hmem
  rw [hWo] at this
  exact h7 this

end CFSG.LeanEval.Ore.M.C5B.B5B
