module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.CoverG
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Core5
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Mod7Lin

/-!
# C5B-J: `7 ∤ |C(z) ⊓ C(v″)|` in `Gmat`

An element `y` of `C(z) = 5^{1+6}.(2.J₂)` (`= ⟨a,b⟩ · Q`) of order `7` commuting with `v″` acts on `Q/Z = 𝔽₅⁶`
by a matrix `X` of order dividing `7` commuting with the matrix `N` of the involution `v″`
(`N ≠ ±1`); `eq_one_of_commute_seven` gives `X = 1`, so `y` lies in `Q`, a `5`-group.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

/-- a list-matrix as a matrix over `𝔽₅` -/
@[expose] def toMat (A : List (List ℕ)) : Matrix (Fin 6) (Fin 6) (ZMod 5) :=
  Matrix.of fun i j => ((Amat A i j : ℕ) : ZMod 5)

theorem toMat_mmul (X Y : List (List ℕ)) : toMat (mmul X Y) = toMat X * toMat Y := by
  ext i k
  simp only [toMat, Matrix.of_apply, Matrix.mul_apply, Amat_mmul]
  rw [ZMod.natCast_mod]
  push_cast
  rfl

theorem toMat_idM : toMat idM = 1 := by
  ext i k
  simp only [toMat, Matrix.of_apply, Amat_idM, Matrix.one_apply]
  split_ifs <;> simp

theorem toMat_mpow (M : List (List ℕ)) (n : ℕ) : toMat (mpow M n) = toMat M ^ n := by
  induction n with
  | zero => simp [mpow, toMat_idM]
  | succ n ih => rw [mpow, toMat_mmul, ih, pow_succ']

variable {G : Type*} [Group G] {D : HeisData G}

theorem Act_Qfull [Finite G] {q : G} (hq : q ∈ Qfull D) : Act D q idM := by
  intro i
  have h1 := Act_one D (G := G) i
  rw [map_one, one_mul, inv_one, mul_one] at h1
  rw [← h1]
  have hq' : piQ D q ∈ Qb (pq D) := hq
  have hc := Qb_comm (D := D) (piQ D q) (pq D i) hq' (Subgroup.subset_closure ⟨i, rfl⟩)
  rw [hc]
  group

namespace JSetup

/-- an element `y` of order dividing `7` of `G = C(z)` commuting with an involution `v` whose action
matrix is `≠ ±1` is trivial -/
theorem seven_trivial [Finite G] (S : JSetup D) (hCs : Nat.card S.Cs ≤ 6048000)
    (hG : Nat.card G ≤ 5 ^ 7 * 1209600) {v : G} {Mv : List (List ℕ)} (hv : Act D v Mv)
    (hMv : WFM Mv) (hvv : mmul Mv Mv = idM) (hN1 : toMat Mv ≠ 1) (hN2 : toMat Mv ≠ -1)
    {y : G} (hy : y ^ 7 = 1) (hcom : y * v = v * y) : y = 1 := by
  haveI hQn : (Qfull D).Normal := S.normal_Qfull hG
  have hy' : y ∈ Subgroup.closure ({S.a, S.b} : Set G) ⊔ Qfull D := by
    rw [S.top_eq_ab_Qfull hG]; trivial
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hy'
  obtain ⟨c, hc, q, hq, rfl⟩ := hy'
  have hcCs : c ∈ S.Cs := S.closure_ab_le_Cs hc
  obtain ⟨W, hW⟩ := S.exists_word hCs hcCs
  have hq' := Act_Qfull (D := D) hq
  have hqi := Act_Qfull (D := D) ((Qfull D).inv_mem hq)
  have hact := Act_mul D hW hq'
  set My := mmul idM (wordMat S.MA S.MAi S.MB S.MBi W) with hMy
  have hMyW : WFM My := WFM_mmul _ _
  have h7 : mpow My 7 = idM :=
    Act_unique S.hω (Act_pow hact 7) (by rw [hy]; exact Act_one D) (WFM_mpow _ _) WFM_idM
  have hA1 : Act D ((c * q) * v) (mmul Mv My) := Act_mul D hact hv
  have hA2 : Act D (v * (c * q)) (mmul My Mv) := Act_mul D hv hact
  rw [hcom] at hA1
  have hcm : mmul Mv My = mmul My Mv :=
    Act_unique S.hω hA1 hA2 (WFM_mmul _ _) (WFM_mmul _ _)
  have hX : toMat My ^ 7 = 1 := by rw [← toMat_mpow, h7, toMat_idM]
  have hXN : toMat My * toMat Mv = toMat Mv * toMat My := by
    have := congrArg toMat hcm
    rw [toMat_mmul Mv My, toMat_mmul My Mv] at this
    exact this.symm
  have hNN : toMat Mv * toMat Mv = 1 := by rw [← toMat_mmul, hvv, toMat_idM]
  have hX1 := eq_one_of_commute_seven _ _ hX hXN hNN hN1 hN2
  have hX1' : toMat My = toMat idM := hX1.trans toMat_idM.symm
  have hy1 : Act D (c * q) idM := by
    intro i
    rw [hact i, Pp_mod_pq D (Amat My i), Pp_mod_pq D (Amat idM i)]
    congr 1
    funext k
    have := congrFun (congrFun hX1' i) k
    simp only [toMat, Matrix.of_apply] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  have hc1 : Act D c idM := by
    have := Act_mul D hy1 hqi
    rw [mul_inv_cancel_right] at this
    have e : mmul idM idM = idM := by decide +kernel
    rwa [e] at this
  obtain ⟨k, hk⟩ := S.eq_zpow_of_Act hCs (one_mem _) hcCs (Act_one D) hc1
  have hcz : c ∈ Qfull D := by
    rw [hk, one_mul]
    exact Subgroup.pow_mem _ (zpowers_le_Qfull (Subgroup.mem_zpowers _)) k
  have hyQ : c * q ∈ Qfull D := mul_mem hcz hq
  obtain ⟨n, hn⟩ := isPGroup_Qfull D ⟨c * q, hyQ⟩
  have hn' : (c * q) ^ (5 ^ n) = 1 := by simpa using congrArg Subtype.val hn
  have hd : orderOf (c * q) ∣ Nat.gcd 7 (5 ^ n) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hy) (orderOf_dvd_of_pow_eq_one hn')
  have hcop : Nat.gcd 7 (5 ^ n) = 1 := Nat.Coprime.pow_right n (by norm_num)
  rw [hcop, Nat.dvd_one, orderOf_eq_one_iff] at hd
  exact hd

end JSetup

end CFSG.LeanEval.Ore.M.C5B

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.LeanEval.Ore.M.C5B

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

theorem wm_vpp_WFM : WFM (T2.wm T2.Wvpp) := by decide +kernel
theorem wm_vpp_sq : mmul (T2.wm T2.Wvpp) (T2.wm T2.Wvpp) = idM := by decide +kernel
theorem wm_vpp_ne_one : toMat (T2.wm T2.Wvpp) ≠ 1 := by decide +kernel
theorem wm_vpp_ne_neg : toMat (T2.wm T2.Wvpp) ≠ -1 := by decide +kernel

/-- **`7 ∤ |C(gz) ⊓ C(v″)|`**, `v″ = gw c5_vpp`, given the order bounds on `C(gz)` and `C(gz) ⊓ C(gw wcW)`. -/
theorem not_seven_dvd_inf_gz_vpp [Finite Gmat]
    (hcardz : Nat.card (Subgroup.centralizer ({gz} : Set Gmat)) = 5 ^ 7 * 1209600)
    (hCw : Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw wcW} : Set Gmat)) = 6048000) :
    ¬ 7 ∣ Nat.card ↥(Subgroup.centralizer ({gz} : Set Gmat) ⊓
      Subgroup.centralizer ({gw Id.c5_vpp} : Set Gmat)) := by
  intro hd
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 7 hd
  have hyz : (y : Gmat) * gz = gz * y := Subgroup.mem_centralizer_singleton_iff.1 y.2.1
  have hyv : (y : Gmat) * gw Id.c5_vpp = gw Id.c5_vpp * y :=
    Subgroup.mem_centralizer_singleton_iff.1 y.2.2
  let yH : HG := ⟨y, mem_HG hyz.symm⟩
  have h7 : yH ^ 7 = 1 := by
    apply Subtype.ext
    show ((y : Gmat)) ^ 7 = 1
    have : y ^ 7 = 1 := by rw [← hy]; exact pow_orderOf_eq_one y
    have h' := congrArg Subtype.val this
    exact h'
  have hcom : yH * xvppE = xvppE * yH := Subtype.ext hyv
  have hG : Nat.card HG ≤ 5 ^ 7 * 1209600 := hcardz.le
  have h1 : yH = 1 :=
    JS.seven_trivial (JS_hCs hCw.le) hG JS_avpp wm_vpp_WFM wm_vpp_sq wm_vpp_ne_one wm_vpp_ne_neg h7 hcom
  have : (y : Gmat) = 1 := congrArg Subtype.val h1
  have h2 : y = 1 := Subtype.ext this
  rw [h2, orderOf_one] at hy
  omega

end CFSG.LeanEval.Ore.M.C5B.Gmat
