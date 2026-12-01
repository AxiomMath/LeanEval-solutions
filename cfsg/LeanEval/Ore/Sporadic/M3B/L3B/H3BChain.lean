module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBCensus

/-!
# The corpus 3-element census, for an arbitrary conjugation-invariant predicate

Copy of the chain `goodK_of_same_data` … `goodK_of_pow_three` (`MonsterThreeBRoots`, `MonsterThreeBCensus`)
with `GoodK` replaced by any `Good : Gmat → Prop` closed under conjugation (`ConjInv`).  The proofs
only used `goodK_conj`.
-/

public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.H3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.Open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated CFSG.Monster.B.Pinned
open _root_.Timmesfeld.M3B (F3 Vec Mat E AD vget vofFn zeroV mget aget B0 LA LM nfD cubeE zconjE WT
  fibreOK fibreFull fibreAffs fibreGensOK fibreGenOK fT fLam fGenWords fRootV repD tD adOf
  ptOf fpt unpack pack nPts affOf affApply adMat meq sigW eOf adPow ofDigits3 tMats matOf mone)

/-- conjugation invariance -/
class ConjInv (Good : Gmat → Prop) : Prop where
  conj : ∀ x c : Gmat, Good x → Good (c * x * c⁻¹)

variable {Good : Gmat → Prop} [ConjInv Good]

/-- A conjugation-invariant predicate `Good` is stable under conjugation (restated from `ConjInv`). -/
theorem goodP_conj {x : Gmat} (h : Good x) (c : Gmat) : Good (c * x * c⁻¹) := ConjInv.conj x c h

/-- Conjugation-invariant `Good` holds at `c x c⁻¹` iff at `x`. -/
theorem goodP_iff_conj (x c : Gmat) : Good (c * x * c⁻¹) ↔ Good x := by
  refine ⟨fun h => ?_, fun h => goodP_conj h c⟩
  have := goodP_conj h c⁻¹
  simpa [mul_assoc] using this

variable (Good) in
/-- `RootGood` for `Good` -/
@[expose] def RootGoodP (c : ℕ × List ℕ × ℕ × List ℕ) : Prop :=
  if c.2.2.1 = 0 ∨ c.2.2.1 = 1 then True
  else if c.2.2.1 = 3 then Good (repG c.1 c.2.1)
  else if c.2.2.1 = 4 then Good tbw
  else ∀ e < 3, Good (repG c.1 c.2.1 * tbw ^ e)

/-- Census step: an element `y` of `tbL` with the same action data as a `Good` root `R` is `Good`
(generalising `goodK_of_same_data`). -/
theorem goodP_of_same_data
    (hP : ∀ P : Subgroup Gmat, P ≤ CQ → IsPGroup 3 P → P ≤ Subgroup.zpowers tbw) [Finite Gmat]
    {R y : Gmat} {D : ActD 12} (hR : R ∈ tbL) (hRD : IsAct tbSys R D) (hD : D ≠ idD 12)
    (hR3 : R ^ 3 = 1) (hgood : ∀ e < 3, Good (R * tbw ^ e)) (hy : y ∈ tbL)
    (hyD : IsAct tbSys y D) (hy3 : y ^ 3 = 1) : Good y := by
  obtain ⟨b, e, he, hb⟩ :=
    exists_conj_of_same_data hP hR hRD hD (by rw [hR3]; exact one_mem _) hy hyD hy3
  have h := hgood e he
  rw [← hb] at h
  exact (goodP_iff_conj y b).1 h

/-- Census step: an element of `tbL` of order 3 with trivial action data is `Good` as soon as `tbw`
is. -/
theorem goodP_of_idData
    (hP : ∀ P : Subgroup Gmat, P ≤ CQ → IsPGroup 3 P → P ≤ Subgroup.zpowers tbw) [Finite Gmat]
    {y : Gmat} (hy : y ∈ tbL) (hyD : IsAct tbSys y (idD 12)) (hy3 : y ^ 3 = 1) (hy1 : y ≠ 1)
    (hw : Good tbw) : Good y := by
  have hyC : y ∈ CQ := ⟨mem_centralizer_of_isAct hyD, hy⟩
  have hyo : orderOf y = 3 := orderOf_eq_prime hy3 hy1
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hyp : IsPGroup 3 (Subgroup.zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hyo, pow_one])
  have hyw := hP _ ((Subgroup.zpowers_le).2 hyC) hyp (Subgroup.mem_zpowers y)
  obtain ⟨e, he, rfl⟩ := exists_pow_eq_of_mem_zpowers hyw
  interval_cases e
  · exact absurd (pow_zero tbw) hy1
  · rwa [pow_one]
  · have h2 : tbb₁⁻¹ * tbw * tbb₁ = tbw ^ 2 := isAct_b₁.2
    rw [← h2]
    have := goodP_conj hw tbb₁⁻¹
    rwa [inv_inv] at this

/-- If `u ∈ Q` satisfies `u⁻¹ R u = R tbw`, goodness of `R` propagates to all `R * tbw ^ e`. -/
theorem goodP_mul_pow_of_collapse {R u : Gmat} (hu : u ∈ QQ) (hc : u⁻¹ * R * u = R * tbw)
    (hR : Good R) : ∀ e, Good (R * tbw ^ e)
  | 0 => by rwa [pow_zero, mul_one]
  | e + 1 => by
    have ih := goodP_mul_pow_of_collapse hu hc hR e
    have hw : u * tbw ^ e = tbw ^ e * u :=
      tbCommData.commute_of_mem hu (Subgroup.pow_mem _ (Subgroup.mem_zpowers tbw) e)
    have h := goodP_conj ih u⁻¹
    rw [inv_inv] at h
    have e1 : u⁻¹ * (R * tbw ^ e) * u = R * tbw ^ (e + 1) := by
      calc u⁻¹ * (R * tbw ^ e) * u = u⁻¹ * R * (tbw ^ e * u) := by group
        _ = u⁻¹ * R * u * tbw ^ e := by rw [← hw]; group
        _ = R * tbw ^ (e + 1) := by rw [hc, pow_succ']; group
    rwa [e1] at h

/-- Census step: an order-3 element of `tbL` matching a checked root claim is `Good`. -/
theorem goodP_of_claim (hinv : letterInvCheck () = true)
    (hP : ∀ P : Subgroup Gmat, P ≤ CQ → IsPGroup 3 P → P ≤ Subgroup.zpowers tbw) [Finite Gmat]
    {c : ℕ × List ℕ × ℕ × List ℕ} (ht3 : tG c.1 ^ 3 = 1) (hok : rootOK c = true)
    (hgood : RootGoodP Good c) {y : Gmat} (hy : y ∈ tbL) (hy3 : y ^ 3 = 1) (hy1 : y ≠ 1)
    (hyD : IsAct tbSys y (toD (repD c.1 c.2.1))) : Good y := by
  obtain ⟨k, v, s, yv⟩ := c
  simp only at ht3 hyD
  have hRD := isAct_repG hinv k v
  unfold rootOK at hok
  unfold RootGoodP at hgood
  simp only at hok hgood
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0] at hok
    exact (false_of_adPow hyD hy3 (by simpa using hok)).elim
  by_cases hs4 : s = 4
  · rw [ite_eq_right hs0, ite_eq_left hs4] at hok
    have hid : toD (repD k v) = idD 12 := by rw [adEq_sound hok, toD_adOne]
    rw [hid] at hyD
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hs4] at hgood
    exact goodP_of_idData hP hy hyD hy3 hy1 hgood
  rw [ite_eq_right hs0, ite_eq_right hs4] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hnid, hcube⟩, hcol⟩ := hok
  have hD : toD (repD k v) ≠ idD 12 := by
    intro h
    rw [← toD_adOne] at h
    rw [adEq_complete h] at hnid
    simp at hnid
  have hcu := cube_eq (isAct_tG hinv k) ht3 (eOf v 0)
  by_cases hs1 : s = 1
  · rw [ite_eq_left hs1] at hcube
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcube
    obtain ⟨hc0, hc1⟩ := hcube
    have hR3 : repG k v ^ 3 = tbw ^ (ThreeBNF.toZ (cubeE (B0 ()) (tDk k) (eOf v 0)).2).val := by
      rw [repG, hcu, ← eeq_sound hc0, toE_zero_pair, tbSys_nf_zero]
    refine (false_of_same_data hP (repG_mem k v) hRD hD ?_ ?_ hy hyD hy3).elim
    · rw [hR3]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers tbw) _
    · rw [hR3]
      refine pow_ne_one_of_lt_orderOf ?_ ?_
      · rw [toZ_val]
        intro h0
        exact hc1 (Fin.ext h0)
      · rw [orderOf_tbw, toZ_val]
        exact Fin.isLt _
  rw [ite_eq_right hs1] at hcube
  have hR3 : repG k v ^ 3 = 1 := by
    rw [repG, hcu, eeq_sound hcube, toE_eone, Sys.nf_eone]
  by_cases hs3 : s = 3
  · rw [hs3] at hcol
    simp only [bne_self_eq_false, Bool.false_or] at hcol
    rw [ite_eq_right (by omega), ite_eq_left hs3] at hgood
    have hz := zconj_eq (isAct_tG hinv k) (eOf v 0) (eOf yv 0)
    rw [eeq_sound hcol, toE_emul, toE_zero_pair, ← tbSys_B, ← Sys.nf_mul tbSys_good,
      tbSys_nf_zero, toZ_one, ZMod.val_one, pow_one] at hz
    refine goodP_of_same_data hP (repG_mem k v) hRD hD hR3
      (fun e _ => goodP_mul_pow_of_collapse (u := tbSys.nf (toE (eOf yv 0))) (tbSys_nf_mem _) ?_
        hgood e) hy hyD hy3
    unfold repG
    rw [hz, mul_assoc]
  · rw [ite_eq_right (by omega), ite_eq_right hs3, ite_eq_right hs4] at hgood
    exact goodP_of_same_data hP (repG_mem k v) hRD hD hR3 hgood hy hyD hy3

/-- Census step: an order-3 element of `tbL` whose fibre root is among the claims is `Good`. -/
theorem goodP_of_fibre (hinv : letterInvCheck () = true)
    (hP : ∀ P : Subgroup Gmat, P ≤ CQ → IsPGroup 3 P → P ≤ Subgroup.zpowers tbw) [Finite Gmat]
    (hroots : rootsOK () = true) (ht3 : ∀ k < 4, tG k ^ 3 = 1)
    (hgood : ∀ c ∈ rootClaims, RootGoodP Good c) {k : ℕ} (hk4 : k < 4) (hk : FibreRoots k)
    {p : ℕ} (hp : p < nPts) {x : Gmat} (hx : x ∈ tbL) (hx3 : x ^ 3 = 1) (hx1 : x ≠ 1)
    (hxD : IsAct tbSys x (toD (fpt (fT k) (fLam k) (unpack p)))) : Good x := by
  obtain ⟨g, hg, v, hv, hgx⟩ := hk p hp x hxD
  obtain ⟨c, hc, hck, hcv⟩ := rootClaims_cover k hk4 v hv
  have hok : rootOK c = true := List.all_eq_true.1 hroots c hc
  have hyL : g⁻¹ * x * g ∈ tbL := tbL.mul_mem (tbL.mul_mem (tbL.inv_mem hg) hx) hg
  have hy3 : (g⁻¹ * x * g) ^ 3 = 1 := by rw [conj_pow_inv, hx3]; group
  have hy1 : g⁻¹ * x * g ≠ 1 := by
    intro h
    apply hx1
    calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      _ = 1 := by rw [h]; group
  have hy := goodP_of_claim hinv hP (c := c) (by rw [hck]; exact ht3 k hk4) hok (hgood c hc) hyL hy3
    hy1 (by rw [hck, hcv]; exact hgx)
  have := goodP_conj hy g
  simpa [mul_assoc] using this

/-- Census: every nontrivial order-3 element of `tbL` is `Good`. -/
theorem goodP_of_mem_tbL (hinv : letterInvCheck () = true) (hsyl : SylFact)
    (hP : ∀ P : Subgroup Gmat, P ≤ CQ → IsPGroup 3 P → P ≤ Subgroup.zpowers tbw) [Finite Gmat]
    (hroots : rootsOK () = true) (hfib : ∀ k < 4, FibreRoots k) (ht3 : ∀ k < 4, tG k ^ 3 = 1)
    (hgood : ∀ c ∈ rootClaims, RootGoodP Good c) {x : Gmat} (hx : x ∈ tbL) (hx3 : x ^ 3 = 1)
    (hx1 : x ≠ 1) : Good x := by
  by_cases hρ : CommData.actMat 3 tbq tbw tbM x = 1
  · obtain ⟨D, hD⟩ := exists_isAct hx
    have hl := lam_eq_one hD hx3
    have hm : (Matrix.of fun i => (D.1 i).1) = toMatrix (fT 0) := by
      rw [← actMat_of_isAct hD, hρ]
      unfold fT
      rw [ite_eq_left rfl, toMatrix_mone]
    have hT : ∀ i, (D.1 i).1 = toMat (fT 0) i := fun i => congrFun hm i
    have hL : D.2 = ThreeBNF.toZ (fLam 0) := by
      unfold fLam
      rw [ite_eq_left rfl, hl, toZ_one]
    obtain ⟨p, hp, hxp⟩ := exists_fpt_of_isAct hD hT hL
    exact goodP_of_fibre hinv hP hroots ht3 hgood (k := 0) (by norm_num) (hfib 0 (by norm_num))
      hp hx hx3 hx1 hxp
  · obtain ⟨g, hg, j, hj, hgx⟩ := exists_conj_tMats hsyl hx hx3 hρ
    obtain ⟨y, hydef⟩ : ∃ y, y = g⁻¹ * x * g := ⟨_, rfl⟩
    rw [← hydef] at hgx
    have hy : y ∈ tbL := by
      rw [hydef]; exact tbL.mul_mem (tbL.mul_mem (tbL.inv_mem hg) hx) hg
    have hy3 : y ^ 3 = 1 := by rw [hydef, conj_pow_inv, hx3]; group
    have hy1 : y ≠ 1 := by
      intro h
      apply hx1
      calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
        _ = 1 := by rw [← hydef, h]; group
    obtain ⟨D, hD⟩ := exists_isAct hy
    have hl := lam_eq_one hD hy3
    have htD := isAct_evalG hinv sigW[j]!
    have ht3' : evalG letterG sigW[j]! ^ 3 = 1 := by
      have := ht3 (j + 1) (by omega)
      unfold tG at this
      rwa [ite_eq_right (by omega), Nat.add_sub_cancel] at this
    have hm : (Matrix.of fun i => (D.1 i).1) =
        Matrix.of fun i => ((toD (adOf (B0 ()) (LA ()) sigW[j]!)).1 i).1 := by
      rw [← actMat_of_isAct hD, hgx, tMats_get hj, ← actMat_evalG, actMat_of_isAct htD]
    have hfT : fT (j + 1) = adMat (tD (j + 1)) := by
      unfold fT; rw [ite_eq_right (by omega)]
    have hT : ∀ i, (D.1 i).1 = toMat (fT (j + 1)) i := by
      intro i
      rw [hfT, toMat_adMat_row, tD_succ]
      exact congrFun hm i
    have hL : D.2 = ThreeBNF.toZ (fLam (j + 1)) := by
      have h2 : fLam (j + 1) = (tD (j + 1)).2 := by
        unfold fLam; rw [ite_eq_right (by omega)]
      rw [h2, hl, tD_succ]
      exact (lam_eq_one htD ht3').symm
    obtain ⟨p, hp, hyp⟩ := exists_fpt_of_isAct hD hT hL
    have hyg := goodP_of_fibre hinv hP hroots ht3 hgood (k := j + 1) (by omega)
      (hfib _ (by omega)) hp hy hy3 hy1 hyp
    rw [hydef] at hyg
    have := goodP_conj hyg g
    simpa [mul_assoc] using this

/-- Census: every nontrivial element `x` with `x^3 = 1` of the Monster model `Gmat` is `Good`. -/
theorem goodP_of_pow_three (hinv : letterInvCheck () = true) (hsyl : SylFact)
    (hroots : rootsOK () = true) (hfib : ∀ k < 4, FibreRoots k) (ht3 : ∀ k < 4, tG k ^ 3 = 1)
    (hgood : ∀ c ∈ rootClaims, RootGoodP Good c) {x : Gmat} (hx3 : x ^ 3 = 1) (hx1 : x ≠ 1) :
    Good x := by
  have : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hx : orderOf x = 3 := orderOf_eq_prime hx3 hx1
  obtain ⟨g, hg⟩ := exists_conj_mem_tbL hsyl hx
  have hy3 : (g * x * g⁻¹) ^ 3 = 1 := by rw [conj_pow, hx3]; group
  have hy1 : g * x * g⁻¹ ≠ 1 := by
    intro h
    apply hx1
    calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
      _ = 1 := by rw [h]; group
  have h := goodP_of_mem_tbL hinv hsyl (le_zpowers_of_le_CQ hsyl) hroots hfib ht3 hgood hg hy3
    hy1
  exact (goodP_iff_conj x g).1 h

end CFSG.LeanEval.Ore.M.H3B

end
