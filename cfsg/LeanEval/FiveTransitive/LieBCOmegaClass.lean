module

public import LeanEval.FiveTransitive.SiegelClass
public import LeanEval.FiveTransitive.LieDForms

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open CFSG.LieType.Universal.Spin QuadraticMap CFSG.Open

section Odd

variable (n : ℕ) {K : Type} [Field K] [Finite K]

/-- `(Fin n ⊕ Fin n ⊕ Unit → K) ≃ (Fin n → K) × (Fin n → K) × K`. -/
@[expose] def eOdd : (Fin n ⊕ Fin n ⊕ Unit → K) ≃ (Fin n → K) × (Fin n → K) × K where
  toFun v := (fun i => v (.inl i), fun i => v (.inr (.inl i)), v (.inr (.inr ())))
  invFun p := Sum.elim p.1 (Sum.elim p.2.1 (fun _ => p.2.2))
  left_inv v := by ext (i | i | ⟨⟩) <;> rfl
  right_inv p := by rcases p with ⟨x, y, u⟩; rfl

theorem card_zeros_odd (h2 : (2 : K) ≠ 0) :
    Nat.card {v : Fin n ⊕ Fin n ⊕ Unit → K // quadOdd n K v = 0} = Nat.card K ^ (2 * n) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  have h := card_zeros_hyp (K := K) (J := Fin n) (R := K) (fun w => w ^ 2)
  have h0 : Fintype.card {w : K // w ^ 2 = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp⟩, fun w => ?_⟩
    apply Subtype.ext
    simpa using w.2
  have e : Fintype.card {v : Fin n ⊕ Fin n ⊕ Unit → K // quadOdd n K v = 0} =
      Fintype.card {v : (Fin n → K) × (Fin n → K) × K // v.1 ⬝ᵥ v.2.1 + (fun w : K => w ^ 2) v.2.2 = 0} := by
    refine Fintype.card_congr (Equiv.subtypeEquiv (eOdd n) fun v => ?_)
    simp [quadOdd_apply, eOdd, dotProduct]
  rw [h0, Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, e]
  have hq : 0 < Fintype.card K := Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_right hq
  rw [h]
  have : Fintype.card K ^ (2 * n) * Fintype.card K = Fintype.card K ^ (2 * n + 1) := (pow_succ _ _).symm
  rw [this]
  simp only [one_mul]
  have hA : 1 ≤ Fintype.card K ^ n := Nat.one_le_pow _ _ hq
  zify [hA]
  ring

theorem odd_nd (h2 : (2 : K) ≠ 0) :
    ∀ x : Fin n ⊕ Fin n ⊕ Unit → K, x ≠ 0 → ∃ y, polar (quadOdd n K) x y ≠ 0 := by
  intro x hx
  by_contra h
  push Not at h
  exact hx ((nondegenerate_polarBilin_quadOdd n K h2).1 x (fun y => by simpa using h y))

theorem arith_odd (q n C : ℕ) (hq : 3 ≤ q) (hn : 3 ≤ n)
    (h : C * (q * (q ^ 2 - 1)) + (q ^ (2 * n) - 1) * ((q - 1) * q ^ (2 * n - 1)) ≤
      (q ^ (2 * n) - 1) * q ^ (2 * n)) : C ≤ 2 * q ^ (4 * n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have e2 : 4 * (m + 1) - 4 = 4 * m := by omega
  rw [e1] at h
  rw [e2]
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
  have h5 : q ^ 2 ≤ 2 * (q ^ 2 - 1) := by
    have : 2 ≤ q ^ 2 := by nlinarith
    omega
  have h6 : C * q ^ 2 ≤ 2 * q ^ (4 * m + 2) := by
    calc C * q ^ 2 ≤ C * (2 * (q ^ 2 - 1)) := Nat.mul_le_mul_left _ h5
      _ = 2 * (C * (q ^ 2 - 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h4
  have h7 : C * q ^ 2 ≤ 2 * q ^ (4 * m) * q ^ 2 := by
    calc C * q ^ 2 ≤ 2 * q ^ (4 * m + 2) := h6
      _ = _ := by rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_right h7 (by positivity)

theorem odd_class (hr : 3 ≤ n) (h2 : (2 : K) ≠ 0) :
    ∃ g : StatedProj (StatedOmega (ι := Fin n ⊕ Fin n ⊕ Unit) (K := K) (StatedQuadOdd n K)),
      g ≠ 1 ∧ Nat.card {h // IsConj g h} ≤ 2 * Nat.card K ^ (4 * n - 4) := by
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
  exact arith_odd (Nat.card K) n _ hq2 hr (by simpa using hg2)

end Odd

end CFSG.Applications.LeanEval.FiveTransitive.Siegel
