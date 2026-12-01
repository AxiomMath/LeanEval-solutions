module

public import LeanEval.Ore.Sporadic.MLoc.X25.Reduce
public import LeanEval.Ore.Sporadic.MLoc.X25.Cert

/-!
# X25, Step G: glue

`stepG`: for `Ω ∈ Cs` acting by `A = Lat5 i` (`i ≠ 0`), `Ω^5 = 1`, `r ∈ Q` with `(Ω r)^5 ≠ 1`, some
involution of the Monster commutes with `Ω r`.

Proof.  `r = sec v * z^c` (`exists_sec_of_mem_Qfull`, `JS_w_negM`); `(Ω r)^5 = (Ω sec v)^5 = z^{qA v}`
(`fifth_power`, `cert_sum`), so `qA v ≠ 0`; `cert_witness` gives `(W, u)`, `T = wordMat W`.
Conjugating `Ω sec v` by `sec u` gives `Ω * sec v' * z^m` with `v' = vshift (A⁻¹ = A^4) v u`
(`sec_mul`, `sec_inv`, `conj_sec` for `Ω⁻¹`, `Act_pow`).  `Reach_word` lifts `T` to `t₀ ∈ Cs` acting by `T`;
`t₀² ∈ ⟨z⟩` (`Reach_unique_el`/`eq_zpow_of_Act`), so `t = t₀^5` is an involution (`T ≠ 1`) of `Cs` acting by `T`.
`t Ω t⁻¹ = Ω z^m`, `m = 0` as `t² = 1`; `t` fixes `sec v'` (`conj_sec`), so commutes with `Ω sec v' z^m`;
`sec u⁻¹ t sec u` is the involution commuting with `Ω r`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

namespace X25

open HeisData

theorem vshift_eq (B : List (List ℕ)) {v u : List ℕ} (hv : Norm v) (hu : Norm u) :
    (vadd (vadd (mv B u) v) (u.map (4 * ·))).map (· % 5) = vshift B v u := by
  have ha := (norm_mv B u).1
  apply List.ext_getElem
  · simp [vadd, vshift, ha, hv.1, hu.1]
  · intro n h1 h2
    simp only [vadd, vshift, List.getElem_map, List.getElem_zipWith]
    omega

/-- abstract form of Step G -/
theorem stepG_abs {G : Type*} [Group G] [Finite G] {D : HeisData G} (S : JSetup D) (hT : T2Hyp S)
    (hCs : Nat.card S.Cs ≤ 6048000) (h : SymHyp D S.w) {Ω r : G} {i : ℕ} (hi0 : 0 < i) (hi : i < 25)
    (hΩ : Ω ∈ S.Cs) (hr : r ∈ Qfull D) (hA : Act D Ω (T5.Lat5 i)) (h5 : Ω ^ 5 = 1)
    (hg5 : (Ω * r) ^ 5 ≠ 1) (hω : D.ω = Inst.omegaF) :
    ∃ t : G, t * t = 1 ∧ t ≠ 1 ∧ t * (Ω * r) = (Ω * r) * t := by
  classical
  have hwΩ : Ω * S.w = S.w * Ω := Subgroup.mem_centralizer_singleton_iff.1 hΩ
  have hzc : ∀ (x : G) (n : ℕ), x * D.z ^ n = D.z ^ n * x := fun x n => D.zpow_comm n x
  obtain ⟨v, c, hv, hrv⟩ := exists_sec_of_mem_Qfull h hr
  have hsum := cert_sum hi0 hi v hv
  have h5s := fifth_power h hwΩ hA h5 v hv hsum
  have hzpow5 : ∀ n : ℕ, (D.z ^ n) ^ 5 = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, D.hz5, one_pow]
  have hr5 : (Ω * r) ^ 5 = (Ω * sec D S.w v) ^ 5 := by
    have hcomm : Commute (Ω * sec D S.w v) (D.z ^ c) := hzc _ _
    rw [hrv, ← mul_assoc, hcomm.mul_pow, hzpow5, mul_one]
  have hq : qA Inst.omegaF (T5.Lat5 i) v ≠ 0 := by
    intro h0
    apply hg5
    rw [hr5, h5s, hω, h0, pow_zero]
  obtain ⟨W, u, hW, hu, hT2, hT1, hTA, hTv⟩ := cert_witness hi0 hi v hv hq
  have hReach := S.Reach_word W
  rw [hT.hMA, hT.hMAi, hT.hMB, hT.hMBi] at hReach
  obtain ⟨g0, -, hg0⟩ := hReach
  set T := wordMat T2.MA0 T2.MAi0 T2.MB0 T2.MBi0 W with hTdef
  have hWFM : WFM T := by
    have := WFM_wordMat hT W
    rwa [hT.hMA, hT.hMAi, hT.hMB, hT.hMBi] at this
  set t0 : G := (g0 : G) with ht0
  have ht0C : t0 ∈ S.Cs := g0.2
  have ht0w : t0 * S.w = S.w * t0 := Subgroup.mem_centralizer_singleton_iff.1 ht0C
  obtain ⟨k, hk⟩ := S.eq_zpow_of_Act hCs S.Cs.one_mem (S.Cs.mul_mem ht0C ht0C) (Act_one D)
    (by have := Act_mul D hg0 hg0; rwa [hT2] at this)
  set Zk : G := D.z ^ (2 * k) with hZk
  set t : G := t0 * Zk with htdef
  have ht2 : t * t = 1 := by
    have e : Zk * t0 = t0 * Zk := (hzc t0 _).symm
    calc t0 * Zk * (t0 * Zk) = t0 * (Zk * t0) * Zk := by simp only [mul_assoc]
      _ = (t0 * t0) * (Zk * Zk) := by rw [e]; simp only [mul_assoc]
      _ = 1 := by
        rw [hk, one_mul, hZk, ← pow_add, ← pow_add, show k + (2 * k + 2 * k) = 5 * k by ring,
          pow_mul, D.hz5, one_pow]
  have htT : Act D t T := Act_zpow t0 T (2 * k) hg0
  have htw : t * S.w = S.w * t := by
    calc t0 * Zk * S.w = t0 * (Zk * S.w) := by simp only [mul_assoc]
      _ = t0 * (S.w * Zk) := by rw [(hzc S.w _).symm]
      _ = S.w * (t0 * Zk) := by rw [← mul_assoc, ht0w, mul_assoc]
  have htC : t ∈ S.Cs := Subgroup.mem_centralizer_singleton_iff.2 htw
  have ht1 : t ≠ 1 := by
    intro h1
    rw [h1] at htT
    exact hT1 (Act_unique S.hω (Act_one D) htT WFM_idM hWFM).symm
  -- t commutes with Ω
  have hΩC : Ω ∈ S.Cs := hΩ
  have hΩt : Act D (t * Ω) (mmul (T5.Lat5 i) T) := Act_mul D htT hA
  have hΩt' : Act D (Ω * t) (mmul (T5.Lat5 i) T) := by
    have := Act_mul D hA htT
    rwa [hTA] at this
  obtain ⟨m, hm⟩ := S.eq_zpow_of_Act hCs (S.Cs.mul_mem htC hΩC) (S.Cs.mul_mem hΩC htC) hΩt hΩt'
  have e2 : Ω * t * Ω⁻¹ = t * D.z ^ m := by
    have eZ : D.z ^ m * Ω⁻¹ = Ω⁻¹ * D.z ^ m := (hzc Ω⁻¹ m).symm
    calc Ω * t * Ω⁻¹ = t * Ω * D.z ^ m * Ω⁻¹ := by rw [hm]
      _ = t * Ω * (D.z ^ m * Ω⁻¹) := by simp only [mul_assoc]
      _ = t * Ω * (Ω⁻¹ * D.z ^ m) := by rw [eZ]
      _ = t * D.z ^ m := by group
  have hZZ : D.z ^ m * D.z ^ m = 1 := by
    have e3 : (t * D.z ^ m) * (t * D.z ^ m) = (t * t) * (D.z ^ m * D.z ^ m) := by
      have e : D.z ^ m * t = t * D.z ^ m := (hzc t m).symm
      calc t * D.z ^ m * (t * D.z ^ m) = t * (D.z ^ m * t) * D.z ^ m := by simp only [mul_assoc]
        _ = _ := by rw [e]; simp only [mul_assoc]
    have e4 : (t * D.z ^ m) * (t * D.z ^ m) = 1 := by
      rw [← e2]
      calc Ω * t * Ω⁻¹ * (Ω * t * Ω⁻¹) = Ω * (t * t) * Ω⁻¹ := by group
        _ = 1 := by rw [ht2]; group
    rw [e3, ht2, one_mul] at e4
    exact e4
  have hm1 : D.z ^ m = 1 := by
    rw [← pow_add] at hZZ
    have := orderOf_dvd_of_pow_eq_one hZZ
    rw [D.orderOf_z] at this
    have h5m : 5 ∣ m := by omega
    exact orderOf_dvd_iff_pow_eq_one.1 (by rw [D.orderOf_z]; exact h5m)
  have hΩt_comm : t * Ω = Ω * t := by
    rw [hm, hm1, mul_one]
  -- the conjugating element `sec u`
  have hΩinv : Ω⁻¹ = Ω ^ 4 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h5)).symm
  have hA4 : Act D Ω⁻¹ (mpow (T5.Lat5 i) 4) := by rw [hΩinv]; exact Act_pow hA 4
  have hΩiw : Ω⁻¹ * S.w = S.w * Ω⁻¹ := (Commute.inv_left (show Commute Ω S.w from hwΩ)).eq
  have hconj := conj_sec h hΩiw hA4 u
  rw [inv_inv] at hconj
  have hsuΩ : sec D S.w u * Ω = Ω * sec D S.w (mv (mpow (T5.Lat5 i) 4) u) := by
    rw [← hconj]; group
  have hsecV : sec D S.w (vadd (vadd (mv (mpow (T5.Lat5 i) 4) u) v) (u.map (4 * ·))) =
      sec D S.w (vshift (mpow (T5.Lat5 i) 4) v u) :=
    (sec_mod h _).symm.trans (by rw [vshift_eq _ hv hu])
  obtain ⟨M, hM⟩ : ∃ M : ℕ, sec D S.w u * (Ω * r) * (sec D S.w u)⁻¹ =
      Ω * sec D S.w (vshift (mpow (T5.Lat5 i) 4) v u) * D.z ^ M := by
    have hm1 := sec_mul h (mv (mpow (T5.Lat5 i) 4) u) v (norm_mv _ u).1.ge hv.1.ge
    have hm2 := sec_mul h (vadd (mv (mpow (T5.Lat5 i) 4) u) v) (u.map (4 * ·))
      (by simp [vadd, (norm_mv (mpow (T5.Lat5 i) 4) u).1, hv.1]) (by simp [hu.1])
    rw [← sec_inv h u, hsecV] at hm2
    generalize (3 * form D.ω (mv (mpow (T5.Lat5 i) 4) u) v) % 5 = e1 at hm1
    generalize (3 * form D.ω (vadd (mv (mpow (T5.Lat5 i) 4) u) v) (u.map (4 * ·))) % 5 = e2 at hm2
    have hX : sec D S.w (mv (mpow (T5.Lat5 i) 4) u) * sec D S.w v * (sec D S.w u)⁻¹ =
        sec D S.w (vshift (mpow (T5.Lat5 i) 4) v u) * D.z ^ (e2 + e1) := by
      calc _ = sec D S.w (vadd (mv (mpow (T5.Lat5 i) 4) u) v) * (D.z ^ e1 * (sec D S.w u)⁻¹) := by
            rw [hm1]; simp only [mul_assoc]
        _ = sec D S.w (vadd (mv (mpow (T5.Lat5 i) 4) u) v) * (sec D S.w u)⁻¹ * D.z ^ e1 := by
            rw [← hzc (sec D S.w u)⁻¹ e1]; simp only [mul_assoc]
        _ = _ := by rw [hm2, mul_assoc, ← pow_add]
    refine ⟨e2 + e1 + c, ?_⟩
    calc sec D S.w u * (Ω * r) * (sec D S.w u)⁻¹
        = (sec D S.w u * Ω) * sec D S.w v * (D.z ^ c * (sec D S.w u)⁻¹) := by
          rw [hrv]; simp only [mul_assoc]
      _ = Ω * (sec D S.w (mv (mpow (T5.Lat5 i) 4) u) * sec D S.w v * (sec D S.w u)⁻¹) * D.z ^ c := by
          rw [hsuΩ, ← hzc (sec D S.w u)⁻¹ c]; simp only [mul_assoc]
      _ = _ := by rw [hX, pow_add (D.z) (e2 + e1) c]; simp only [mul_assoc]
  have hconj2 := conj_sec h htw htT (vshift (mpow (T5.Lat5 i) 4) v u)
  rw [hTv] at hconj2
  have hts : t * sec D S.w (vshift (mpow (T5.Lat5 i) 4) v u) =
      sec D S.w (vshift (mpow (T5.Lat5 i) 4) v u) * t := mul_inv_eq_iff_eq_mul.1 hconj2
  have hcomm : t * (Ω * sec D S.w (vshift (mpow (T5.Lat5 i) 4) v u) * D.z ^ M) =
      (Ω * sec D S.w (vshift (mpow (T5.Lat5 i) 4) v u) * D.z ^ M) * t :=
    ((Commute.mul_right (Commute.mul_right hΩt_comm hts) (hzc t M))).eq
  have hg : Ω * r = (sec D S.w u)⁻¹ * (Ω * sec D S.w (vshift (mpow (T5.Lat5 i) 4) v u) * D.z ^ M)
      * sec D S.w u := by rw [← hM]; group
  rw [hg]
  generalize Ω * sec D S.w (vshift (mpow (T5.Lat5 i) 4) v u) * D.z ^ M = X at hcomm ⊢
  generalize sec D S.w u = su
  refine ⟨su⁻¹ * t * su, ?_, ?_, ?_⟩
  · calc su⁻¹ * t * su * (su⁻¹ * t * su) = su⁻¹ * (t * t) * su := by group
      _ = 1 := by rw [ht2]; group
  · intro h1
    apply ht1
    have : t = su * (su⁻¹ * t * su) * su⁻¹ := by group
    rw [this, h1]; group
  · calc su⁻¹ * t * su * (su⁻¹ * X * su) = su⁻¹ * (t * X) * su := by group
      _ = su⁻¹ * (X * t) * su := by rw [hcomm]
      _ = _ := by group

end X25

end CFSG.LeanEval.Ore.M.C5B

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster.Generated CFSG.LeanEval.Ore.M

theorem stepG {Ω r : HG} {i : ℕ} (hi0 : 0 < i) (hi : i < 25) (hΩ : Ω ∈ JS.Cs) (hr : r ∈ Qfull DG)
    (hA : Act DG Ω (T5.Lat5 i)) (h5 : Ω ^ 5 = 1) (hg5 : (Ω * r) ^ 5 ≠ 1) :
    ∃ t : Gmat, orderOf t = 2 ∧ t * ((Ω * r : HG) : Gmat) = ((Ω * r : HG) : Gmat) * t := by
  haveI : Finite Gmat := finite_Gmat'
  have hsym : X25.SymHyp DG JS.w :=
    ⟨by rw [← pow_two]; exact JS_wsq, (DG.hzc JS.w), JS_w_negM⟩
  obtain ⟨t, ht2, ht1, htc⟩ := X25.stepG_abs JS JS_T2 (JS_hCs (le_of_eq card_inf_gz_gw)) hsym hi0 hi
    hΩ hr hA h5 hg5 rfl
  refine ⟨(t : Gmat), orderOf_eq_prime ?_ ?_, congrArg Subtype.val htc⟩
  · rw [pow_two]; exact congrArg Subtype.val ht2
  · intro h1; exact ht1 (Subtype.ext h1)

end CFSG.LeanEval.Ore.M.C5B.Gmat

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.C5B.Gmat

/-- **`X25`**, from Step R and Step G. -/
theorem X25_holds' : X25 := by
  intro g hg h3 h25
  obtain ⟨Ω, r, i, hi0, hi, hΩ, hr, hA, h5, hg5, hno⟩ := reduce g hg h3 h25
  obtain ⟨t, ht, htc⟩ := stepG hi0 hi hΩ hr hA h5 hg5
  exact hno t ht htc

end CFSG.LeanEval.Ore.M
