module

public import LeanEval.Ore.Sporadic.B.P7K.OrbMain
public import LeanEval.Ore.Sporadic.B.P7K.OrbA
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocalElems

/-!
# P7K: the orbit data (final form)

`orbit_data`: vectors `φ j = c_j · B_W` (`W` the 101-dimensional submodule, basis `BWR`) form a regular
orbit of the five generator matrices with the letter tables `LtN`; `φ` is injective on the points
and `xSeven` moves `φ 0`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.KC.BM CFSG.KC.BM.SL CFSG.LeanEval.Ore.CertKitBig
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal
open CFSG.Monster.B

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem len_BWR : BWR.length = 101 := by decide +kernel

theorem len_RRn : ∀ i < 5, (RRn i).length ≤ 101 := by
  have h : (List.range 5).all (fun i => decide ((RRn i).length ≤ 101)) = true := by decide +kernel
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.1 h i (List.mem_range.2 hi))

theorem piv_ok : ∀ a < 101, ∀ b < 101,
    (BWR.getD b 0).testBit (PIV.getD a 0) = decide (b = a) := by
  have h : (List.range 101).all (fun a => (List.range 101).all (fun b =>
      ((BWR.getD b 0).testBit (PIV.getD a 0) == decide (b = a)))) = true := by decide +kernel
  intro a ha b hb
  exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 h a (List.mem_range.2 ha)) b
    (List.mem_range.2 hb))

theorem piv_lt : ∀ a < 101, PIV.getD a 0 < 4370 := by
  have h : (List.range 101).all (fun a => decide (PIV.getD a 0 < 4370)) = true := by
    decide +kernel
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.1 h a (List.mem_range.2 ha))

theorem XL_pivot (c a : ℕ) (ha : a < 101) : ∀ m ≤ 101,
    (XL m BWR c).testBit (PIV.getD a 0) = (decide (a < m) && c.testBit a) := by
  intro m
  induction m with
  | zero => intro _; simp [XL]
  | succ m ih =>
    intro hm
    rw [XL_succ]
    by_cases hc : c.testBit m
    · simp only [hc, if_true, Nat.testBit_xor, ih (by omega), piv_ok a ha m (by omega)]
      by_cases h1 : m = a
      · subst h1; simp [hc]
      · have : a < m + 1 ↔ a < m := by omega
        simp [h1, this]
    · simp only [hc, Bool.false_eq_true, if_false, ih (by omega)]
      by_cases h1 : m = a
      · subst h1; simp [hc]
      · have : a < m + 1 ↔ a < m := by omega
        simp [this]

theorem cg_lt (k : ℕ) : cg k < 2 ^ 101 := by
  unfold cg tg
  exact Nat.and_lt_two_pow _ (by omega)

theorem bitvec_inj {c d : ℕ} (h : bitvec c = bitvec d) (p : ℕ) (hp : p < 4370) :
    c.testBit p = d.testBit p := by
  have := congrFun h ⟨p, hp⟩
  simp only [bitvec] at this
  cases hc : c.testBit p <;> cases hd : d.testBit p <;> simp_all <;> exact absurd this (by decide)

theorem cg_inj {j k : ℕ}
    (h : Matrix.vecMul (bitvec (cg j)) (matOfRows BWR) = Matrix.vecMul (bitvec (cg k)) (matOfRows BWR)) :
    cg j = cg k := by
  rw [vecMul_bitvec BWR _ 101 (by norm_num) len_BWR.le,
    vecMul_bitvec BWR _ 101 (by norm_num) len_BWR.le] at h
  apply Nat.eq_of_testBit_eq
  intro a
  by_cases ha : a < 101
  · have := bitvec_inj h _ (piv_lt a ha)
    rw [XL_pivot _ a ha 101 le_rfl, XL_pivot _ a ha 101 le_rfl] at this
    simpa [ha] using this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (cg_lt j) (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (cg_lt k) (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem cg_pts_inj {j k : ℕ} (hj : j < 80640) (hk : k < 80640) (h : cg j = cg k) : j = k := by
  have key : ∀ t' t, t < t' → t' < 80640 → cg (tg 17 SORTt t) < cg (tg 17 SORTt t') := by
    intro t'
    induction t' with
    | zero => intro t ht; omega
    | succ t' ih =>
      intro t ht ht'
      have h1 := (all_chk t' (by omega)).2
      have h2 : cg (tg 17 SORTt t') < cg (tg 17 SORTt (t' + 1)) := by
        have := (all_chk t' (by omega)).2
        simp only [chkS, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not] at this
        rcases this.2 with h | h
        · omega
        · exact h
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h3 | rfl
      · exact (ih t h3 (by omega)).trans h2
      · exact h2
  have sj := (all_chk j hj).2
  have sk := (all_chk k hk).2
  simp only [chkS, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at sj sk
  have e1 := sj.1.2
  have e2 := sk.1.2
  have l1 := sj.1.1.1
  have l2 := sk.1.1.1
  have : tg 17 SINVt j = tg 17 SINVt k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := key _ _ hl l2; rw [e1, e2, h] at this; exact lt_irrefl _ this
    · have := key _ _ hl l1; rw [e1, e2, h] at this; exact lt_irrefl _ this
  rw [← e1, ← e2, this]

/-- the first point of the orbit, as a row -/
noncomputable def w0 : ℕ := XL 101 BWR (cg 0)

theorem wf_S0 : wfMat (stripsOf [w0]) = true := by unfold w0; decide +kernel

theorem blk_S0 : ∀ s < 69, (blockOf [w0] s).length = rowsSn 4370 s := by
  have h : (List.range 69).all (fun s => (blockOf [w0] s).length == rowsSn 4370 s) = true := by
    unfold w0; decide +kernel
  intro s hs
  exact beq_iff_eq.1 (List.all_eq_true.1 h s (List.mem_range.2 hs))

theorem wf_x : wfMat Seven.x = true := by decide +kernel

theorem x_differs : ∃ j < 4370, (mulSn 4370 Seven.x ((stripsOf [w0]).getD 0 0)).testBit (64 * j) ≠
    ((stripsOf [w0]).getD 0 0).testBit (64 * j) := by
  have h : (List.range 4370).any (fun j =>
      (mulSn 4370 Seven.x ((stripsOf [w0]).getD 0 0)).testBit (64 * j) !=
        ((stripsOf [w0]).getD 0 0).testBit (64 * j)) = true := by
    unfold w0; decide +kernel
  obtain ⟨j, hj, hne⟩ := List.any_eq_true.1 h
  exact ⟨j, List.mem_range.1 hj, by simpa using hne⟩

theorem x_moves : Matrix.vecMul (bitvec w0) (stripMat Seven.x) ≠ bitvec w0 := by
  intro hx
  obtain ⟨j, hj, hne⟩ := x_differs
  have hM0 : matOfRows [w0] = stripMat (stripsOf [w0]) := matOfRows_eq _ wf_S0 blk_S0
  have hrow : (fun c => matOfRows [w0] 0 c) = bitvec w0 := by
    funext c; simp [matOfRows, bitvec]
  have e : (matOfRows [w0] * stripMat Seven.x) 0 ⟨j, hj⟩ = matOfRows [w0] 0 ⟨j, hj⟩ := by
    have : (matOfRows [w0] * stripMat Seven.x) 0 ⟨j, hj⟩ =
        Matrix.vecMul (fun c => matOfRows [w0] 0 c) (stripMat Seven.x) ⟨j, hj⟩ := by
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [this, hrow, hx]
    simp [matOfRows, bitvec]
  rw [hM0, stripMat_eq, stripMat_eq, stripMatG_mul (by norm_num) (stripsOf_length _)
    (by rw [← wfMat_eq]; exact wf_x), stripMatG_apply, stripMatG_apply,
    getD_map_of_lt (by simp [stripsOf_length])] at e
  have := bz_inj e
  simp at this
  exact hne this

/-- **Orbit data**: the regular orbit of the generator matrices on the points, with `φ` injective,
and `xSeven` moving `φ 0`. -/
theorem orbit_data : ∃ φ : ℕ → (Fin 4370 → ZMod 2),
    (∀ j k, j < 80640 → k < 80640 → φ j = φ k → j = k) ∧
    (∀ i : Fin 5, ∀ j < 80640,
      Matrix.vecMul (φ j) (bMat (![sThree, sFour, fSeven, uOne, uTwo] i)) = φ (LtN (i.1 + 5) j)) ∧
    Matrix.vecMul (φ 0) (bMat xSeven) ≠ φ 0 := by
  refine ⟨fun j => Matrix.vecMul (bitvec (cg j)) (matOfRows BWR), ?_, ?_, ?_⟩
  · intro j k hj hk h
    exact cg_pts_inj hj hk (cg_inj h)
  · intro i j hj
    obtain ⟨h3, h4, hf, h1, h2⟩ := bMat_locals
    have hM : bMat (![sThree, sFour, fSeven, uOne, uTwo] i) = stripMat (MS i.1) := by
      fin_cases i <;> simp [MS, h3, h4, hf, h1, h2]
    have hcomm : matOfRows BWR * stripMat (MS i.1) = matOfRows (RRn i.1) * matOfRows BWR := by
      rw [matOfRows_eq BWR wf_BW blk_BW, matOfRows_eq (RRn i.1) (wf_RR i.1 i.2) (blk_RR i.1 i.2)]
      exact strip_comm _ _ _ (stripsOf_length _) (stripsOf_length _) (wf_MS i.1 i.2) wf_BW
        (comm_A i.1 i.2)
    have hB := (all_chk j hj).1
    simp only [chkB, List.all_eq_true, List.mem_range, beq_iff_eq] at hB
    have hBi := hB i.1 i.2
    rw [hM, Matrix.vecMul_vecMul, hcomm, ← Matrix.vecMul_vecMul,
      vecMul_bitvec (RRn i.1) _ 101 (by norm_num) (len_RRn i.1 i.2), hBi]
  · have h0 : Matrix.vecMul (bitvec (cg 0)) (matOfRows BWR) = bitvec w0 :=
      vecMul_bitvec BWR _ 101 (by norm_num) len_BWR.le
    simp only
    rw [h0, bMat_xSeven]
    exact x_moves

end CFSG.LeanEval.Ore.P7K
