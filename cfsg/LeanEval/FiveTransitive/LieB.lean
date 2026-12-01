module

public import LeanEval.FiveTransitive.LieBCOmega
public import LeanEval.FiveTransitive.LieBGeom
public import LeanEval.FiveTransitive.SiegelClass
public import LeanEval.FiveTransitive.LieCSp
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBOdd
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinBBridge
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeB2Carrier
public import LeanEval.FiveTransitive.LieDForms

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Open

theorem arith_B_int (x a : ℤ) (hx : 3 ≤ x) (ha : 27 ≤ a) :
    ((x + 1) * a - 2) * ((x + 1) * a - 3) * (x ^ 2 - 1) > a * a * x ^ 4 := by
  have hc1 : 0 < 2 * x ^ 3 - 2 * x - 1 := by nlinarith [pow_pos (show (0:ℤ) < x by linarith) 2]
  have hpoly : 0 < 27 * (2 * x ^ 3 - 2 * x - 1) - 5 * (x + 1) * (x ^ 2 - 1) := by
    nlinarith [pow_pos (show (0:ℤ) < x by linarith) 2, pow_pos (show (0:ℤ) < x by linarith) 3]
  have hin : 5 * (x + 1) * (x ^ 2 - 1) < a * (2 * x ^ 3 - 2 * x - 1) := by
    nlinarith [mul_le_mul_of_nonneg_right ha hc1.le]
  have e : ((x + 1) * a - 2) * ((x + 1) * a - 3) * (x ^ 2 - 1) - a * a * x ^ 4 =
      a * (a * (2 * x ^ 3 - 2 * x - 1) - 5 * (x + 1) * (x ^ 2 - 1)) + 6 * (x ^ 2 - 1) := by
    ring
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith
  have hapos : 0 < a := by linarith
  nlinarith [mul_pos hapos (sub_pos.mpr hin)]

/-- Arithmetic: sharp class bound vs the index bound `(q+1) q^(2n-3)`. -/
theorem arith_B (q n C : ℕ) (hq : 3 ≤ q) (hn : 3 ≤ n) (hC : C * (q ^ 2 - 1) ≤ q ^ (4 * n - 2)) :
    C < ((q + 1) * q ^ (2 * n - 3) - 2) * ((q + 1) * q ^ (2 * n - 3) - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e1 : 2 * (m + 3) - 3 = 2 * m + 3 := by omega
  have e2 : 4 * (m + 3) - 2 = 4 * m + 10 := by omega
  rw [e1]; rw [e2] at hC
  obtain ⟨A, hA⟩ : ∃ A, A = q ^ (2 * m + 3) := ⟨_, rfl⟩
  rw [← hA]
  have hA27 : 27 ≤ A := by
    rw [hA]
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (2 * m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left hq _
  have hAA : A * A = q ^ (4 * m + 6) := by rw [hA, ← pow_add]; congr 1; omega
  have hq4 : q ^ (4 * m + 10) = A * A * q ^ 4 := by
    rw [hAA, ← pow_add]
  rw [hq4] at hC
  have hq2' : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hL100 : 100 ≤ (q + 1) * A := by nlinarith
  by_contra hcon
  push Not at hcon
  have h2 := Nat.mul_le_mul_right (q ^ 2 - 1) hcon
  have h3 := h2.trans hC
  have hL2 : 2 ≤ (q + 1) * A := by omega
  have hL3 : 3 ≤ (q + 1) * A := by omega
  have h4 : (((q : ℤ) + 1) * A - 2) * (((q : ℤ) + 1) * A - 3) * ((q : ℤ) ^ 2 - 1) ≤ A * A * (q : ℤ) ^ 4 := by
    have := h3
    zify [hq2', hL2, hL3] at this
    exact this
  have := arith_B_int (q : ℤ) (A : ℤ) (by exact_mod_cast hq) (by exact_mod_cast hA27)
  linarith

namespace Siegel

open CFSG.LieType.Universal.Spin QuadraticMap

section Odd

variable (n : ℕ) {K : Type} [Field K] [Finite K]

theorem arith_odd_sharp (q n C : ℕ) (hq : 3 ≤ q) (hn : 3 ≤ n)
    (h : C * (q * (q ^ 2 - 1)) + (q ^ (2 * n) - 1) * ((q - 1) * q ^ (2 * n - 1)) ≤
      (q ^ (2 * n) - 1) * q ^ (2 * n)) : C * (q ^ 2 - 1) ≤ q ^ (4 * n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have e2 : 4 * (m + 1) - 4 = 4 * m := by omega
  rw [e1] at h
  set A := q ^ (2 * m + 1) with hA
  have hq1 : 1 ≤ q := by omega
  have hZ : q ^ (2 * (m + 1)) = q * A := by rw [hA, ← pow_succ']; congr 1
  rw [hZ] at h
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ hq1
  have hT : q * A = (q - 1) * A + A := by
    obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
    simp; ring
  have h1 : C * (q * (q ^ 2 - 1)) ≤ (q * A - 1) * A := by
    have : (q * A - 1) * (q * A) = (q * A - 1) * ((q - 1) * A) + (q * A - 1) * A := by
      rw [← mul_add, ← hT]
    omega
  have h2 : (q * A - 1) * A ≤ q * A * A := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hAA : A * A = q ^ (4 * m + 2) := by
    rw [hA, ← pow_add]; congr 1; omega
  have h3 : C * (q ^ 2 - 1) * q ≤ q ^ (4 * m + 2) * q := by
    calc C * (q ^ 2 - 1) * q = C * (q * (q ^ 2 - 1)) := by ring
      _ ≤ q * A * A := h1.trans h2
      _ = q ^ (4 * m + 2) * q := by rw [mul_assoc, hAA, mul_comm]
  have h4 : C * (q ^ 2 - 1) ≤ q ^ (4 * m + 2) := Nat.le_of_mul_le_mul_right h3 (by omega)
  have e3 : 4 * (m + 1) - 2 = 4 * m + 2 := by omega
  rw [e3]
  exact h4

theorem odd_class_sharp (hr : 3 ≤ n) (h2 : (2 : K) ≠ 0) :
    ∃ g : StatedProj (StatedOmega (ι := Fin n ⊕ Fin n ⊕ Unit) (K := K) (StatedQuadOdd n K)),
      g ≠ 1 ∧ Nat.card {h // IsConj g h} * (Nat.card K ^ 2 - 1) ≤ Nat.card K ^ (4 * n - 2) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hp := polar_quadOdd n K
  have hq := quadOdd_apply n K
  have hcoe : ⇑(quadOdd n K) = StatedQuadOdd n K := coe_quadOdd (n := n) (K := K)
  have hw : Nat.card (Fin n ⊕ Fin n ⊕ Unit → K) = Nat.card K ^ (2 * n - 1) * Nat.card K ^ 2 := by
    rw [Nat.card_fun, ← pow_add]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    congr 1; omega
  obtain ⟨g, hg1, hg2⟩ := exists_class_bound' (Q := quadOdd n K) (StatedQuadOdd n K) hcoe (odd_nd n h2)
    (Pi.single (Sum.inl i0) (1 : K)) (Pi.single (Sum.inl i1) (1 : K)) (Pi.single (Sum.inl i2) (1 : K))
    (Pi.single (Sum.inr (Sum.inl i2)) (1 : K)) (Pi.single (Sum.inr (Sum.inl i0)) (1 : K))
    (by simp [hq, Pi.single_apply]) (by simp [hq, Pi.single_apply]) (by simp [hq, Pi.single_apply])
    (by simp [hq, Pi.single_apply])
    (by simp [hp, Pi.single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm])
    (by simp [hp, Pi.single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm])
    (by simp [hp, Pi.single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm])
    (by simp [hp, Pi.single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm])
    (by simp [hp, Pi.single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm])
    (by simp [hp, Pi.single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm])
    (by simp [hp, Pi.single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm])
    (by simp [hp, Pi.single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm])
    (by
      intro s t hst
      have e1 := congrFun hst (Sum.inl i0)
      have e2 := congrFun hst (Sum.inl i1)
      simp [Pi.single_apply, h01, h01.symm] at e1 e2
      exact ⟨e1, e2⟩)
    _ hw
  refine ⟨g, hg1, ?_⟩
  have hq2 : 3 ≤ Nat.card K := by
    have h10 : (1 : K) ≠ -1 := fun h => h2 (by
      have : (2 : K) = 1 - (-1) := by ring
      rw [this, ← h, sub_self])
    have h0 : (0 : K) ≠ 1 := zero_ne_one
    have h0' : (0 : K) ≠ -1 := fun h => h0 (by simpa using congrArg Neg.neg h)
    have hc : ({0, 1, -1} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h0, h0']), Finset.card_pair h10]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    calc 3 = ({0, 1, -1} : Finset K).card := hc.symm
      _ ≤ _ := Finset.card_le_univ _
  have hZ := card_zeros_odd n h2
  rw [hZ] at hg2
  exact arith_odd_sharp (Nat.card K) n _ hq2 hr (by simpa using hg2)

end Odd

end Siegel

/-- **Node LIE, `Ω(2n+1,Q)`, `Q` odd**, from the Heisenberg index bound and the sharp class bound. -/
theorem SocleSetup.not_pOmegaOdd' {X : Type} [Fintype X] [DecidableEq X]
    {P : Subgroup (Perm X)} {N : Subgroup P} (h : SocleSetup P N) {n p f : ℕ}
    (hmodel : StatedClassicalModel N .POmegaOdd n p f) : False := by
  have hmodel' := hmodel
  obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hmodel'
  have hn : 3 ≤ n := hadm.2.2.1
  have h2 := two_ne_zero_of_card hadm.1 hadm.2.1 hK hadm.2.2.2
  obtain ⟨g0, hg0, hc0⟩ := Siegel.odd_class_sharp (K := K) n hn h2
  have hq3 : 3 ≤ p ^ f := by
    have hp3 : 3 ≤ p := by
      have := hadm.1.two_le
      have := hadm.2.2.2
      omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hadm.1.pos hadm.2.1
  rw [hK] at hc0
  refine h.false_of_class_index (((p ^ f) ^ (4 * n - 2)) / ((p ^ f) ^ 2 - 1))
    ((p ^ f + 1) * (p ^ f) ^ (2 * n - 3)) (e.symm g0)
    (fun h1 => hg0 (by simpa using h1)) ?_ (fun H hH => pOmegaOdd_index_lower' hmodel H hH) ?_
  · rw [card_conj_equiv']
    have h9 : 9 ≤ (p ^ f) ^ 2 := by nlinarith
    have hpos : 0 < (p ^ f) ^ 2 - 1 := by omega
    exact (Nat.le_div_iff_mul_le hpos).2 hc0
  · have key := arith_B (p ^ f) n (((p ^ f) ^ (4 * n - 2)) / ((p ^ f) ^ 2 - 1)) hq3 hn
      (Nat.div_mul_le_self _ _)
    exact key

/-- **Node LIE, family `B`** (`Ω(2r+1,q)`, any characteristic: `q` even reduces to `PSp(2r,q)`). -/
theorem SocleSetup.not_lie_B (hCFSG : TauCeti.ClassificationStatement.{0})
    {X : Type} [Fintype X] [DecidableEq X] {P : Subgroup (Perm X)} {N : Subgroup P}
    (h : SocleSetup P N)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Q : Subgroup (Perm Y)),
      5 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → IsMultiplyPretransitive Q Y 5 →
      alternatingGroup Y ≤ Q ∨ (Fintype.card Y = 12 ∧ Nat.card Q = 95040) ∨
        (Fintype.card Y = 24 ∧ Nat.card Q = 244823040))
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ r q, d.1 = .B r q)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  obtain ⟨d1, hv⟩ := d
  obtain ⟨r, q, hrq⟩ := hd
  simp only at hrq
  subst hrq
  have hr2 : 2 ≤ r := by
    have h1 := (TauCeti.LieTypeIndex.valid_iff _).1 hv
    have h2 := (TauCeti.LieTypeIndex.inStandardRange_iff _).1 h1.1
    simp only at h2
    omega
  -- `B_2(q) = PSp(4,q)` is the rank-two representative of `B_2 = C_2`; it is not an `Ω(2r+1,q)`
  -- model (`StatedLieAdmissible` needs `r ≥ 3`) and belongs with the symplectic family.
  by_cases hr : r = 2
  · subst hr
    have hq2 : q.card ≠ 2 := by
      have h1 := (TauCeti.LieTypeIndex.valid_iff _).1 hv
      have h2 := (TauCeti.LieTypeIndex.inStandardRange_iff _).1 h1.1
      simp only at h2
      intro h; exact h2.2 ⟨trivial, h⟩
    refine h.not_psp_all (n := 2) (p := q.p) (f := q.exponent) ⟨⟨q.prime_p, q.exponent_pos, le_rfl, ?_⟩,
      ↥(TauCeti.ValidLieTypeIndex.fixedField ⟨.B 2 q, hv⟩), inferInstance,
      CFSG.QuasithinUnique.SQTK.finite_validIndex_fixedField _, ?_,
      ⟨e.trans (CFSG.QuasithinUnique.SQTK.typeB2GroupEquivStatedProj q hv)⟩⟩
    · intro h2
      simp only [Prod.mk.injEq] at h2
      exact hq2 (by rw [TauCeti.PrimePower.card_def]; exact h2.2)
    · rw [TauCeti.ValidLieTypeIndex.card_fixedField]
      simp [TauCeti.ValidLieTypeIndex.fieldOrder]
  have hr : 3 ≤ r := by omega
  by_cases hp : q.p = 2
  · exact h.not_psp_all (CFSG.RankThree.PartTwo.Census.statedClassicalModel_typeB_even r q hv hp hr e)
  · exact h.not_pOmegaOdd' (CFSG.RankThree.PartTwo.Census.statedClassicalModel_typeB_odd r q hv hp hr e)

end CFSG.Applications.LeanEval.FiveTransitive
