module

public import LeanEval.Ore.Sporadic.B5B.Cover
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.CoverG

/-!
# B5B-2 in `Gmat`: `Cov.exists_conj_rep` for `G = C(gz)`, `S = JS`, `v'' = gw c5_vpp`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.B5B

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

/-- the `k`-th representative, as an element of `Gmat` -/
@[expose] noncomputable def repGm (k : ℕ) : Gmat := ((repEl JS k : HG) : Gmat)

variable [Finite Gmat]

/-- `xvppE` has order a power of 2. -/
theorem orderOf_xvppE : ∃ b, orderOf xvppE = 2 ^ b := by
  have hd : orderOf xvppE ∣ 2 ^ 1 := orderOf_dvd_of_pow_eq_one (by simpa using xvppE_sq)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  exact ⟨m, hm⟩

/-- Under the centraliser bound, `tEl JS = xvppE`. -/
theorem tEl_JS_eq (hCw : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) ≤ 6048000) : tEl JS = xvppE := by
  obtain ⟨a, ha⟩ := Cov.orderOf_repEl JS_T2 (JS_hCs hCw) (k := 2) (by norm_num)
  obtain ⟨b, hb⟩ := orderOf_xvppE
  exact Cov.eq_of_Act_two (JS_hCs hCw) (Cov.repEl_mem 2) xvppE_mem
    (Cov.Act_tEl JS_T2) JS_avpp ha hb

/-- **B5B-2 in `Gmat`.**  A 2-element of `Gmat` commuting with `gz` and `v'' = gw c5_vpp` is conjugate,
by an element commuting with both, to one of the 13 representatives `repGm k`. -/
theorem cover_Gmat
    (hCw : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) ≤ 6048000)
    (hG : Nat.card HG ∣ 5 ^ 7 * 1209600)
    {h : Gmat} (hz : gz * h = h * gz) (hv : h * gw Id.c5_vpp = gw Id.c5_vpp * h) {n : ℕ}
    (hord : orderOf h = 2 ^ n) :
    ∃ x : Gmat, gz * x = x * gz ∧ x * gw Id.c5_vpp = gw Id.c5_vpp * x ∧
      ∃ k < 13, x * h * x⁻¹ = repGm k := by
  let h' : HG := ⟨h, mem_HG hz⟩
  have hh : h' * tEl JS = tEl JS * h' := by
    rw [tEl_JS_eq hCw]
    exact Subtype.ext hv
  have hord' : orderOf h' = 2 ^ n := by rw [← Subgroup.orderOf_coe]; exact hord
  obtain ⟨x, hx, k, hk, hxk⟩ := Cov.exists_conj_rep JS_T2 (JS_hCs hCw) hG hh hord'
  refine ⟨(x : Gmat), ?_, ?_, k, hk, ?_⟩
  · have := Subgroup.mem_centralizer_iff.1 x.2 gz rfl
    exact this
  · have := congrArg (fun y : HG => (y : Gmat)) hx
    rw [tEl_JS_eq hCw] at this
    exact this
  · have := congrArg (fun y : HG => (y : Gmat)) hxk
    simpa [h', repGm] using this

end CFSG.LeanEval.Ore.M.C5B.B5B
