module

public import LeanEval.FiveTransitive.LieDClassForms
public import LeanEval.FiveTransitive.LieDSharp

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open CFSG.LieType.Universal.Spin QuadraticMap CFSG.Open

section Plus

variable (r : ℕ) {K : Type} [Field K] [Finite K]

theorem plus_nd' : ∀ x : Fin r ⊕ Fin r → K, x ≠ 0 → ∃ y, polar (quadPlus r K) x y ≠ 0 := by
  intro x hx
  by_contra h
  push Not at h
  exact hx ((nondegenerate_polarBilin_quadPlus r K).1 x (fun y => by simpa using h y))

theorem plus_class_sharp (hr : 4 ≤ r) :
    ∃ g : StatedProj (StatedOmega (ι := Fin r ⊕ Fin r) (K := K) (StatedQuadPlus r K)), g ≠ 1 ∧
      Nat.card {h // IsConj g h} ≤ (Nat.card K ^ 2 + 3) * Nat.card K ^ (4 * r - 8) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let i2 : Fin r := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hp := polar_quadPlus r K
  have hq := quadPlus_apply r K
  have hcoe : ⇑(quadPlus r K) = StatedQuadPlus r K := coe_quadPlus r K
  have hw : Nat.card (Fin r ⊕ Fin r → K) = Nat.card K ^ (2 * r - 2) * Nat.card K ^ 2 := by
    rw [Nat.card_fun, ← pow_add]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    congr 1; omega
  obtain ⟨g, hg1, hg2⟩ := exists_class_bound' (Q := quadPlus r K) (StatedQuadPlus r K) hcoe (plus_nd' r)
    (Pi.single (Sum.inl i0) (1 : K)) (Pi.single (Sum.inl i1) (1 : K)) (Pi.single (Sum.inl i2) (1 : K))
    (Pi.single (Sum.inr i2) (1 : K)) (Pi.single (Sum.inr i0) (1 : K))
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
  have hq2 : 2 ≤ Nat.card K := Finite.one_lt_card
  have hZ := card_zeros_plus (K := K) r
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have hZ' := zbound_plus (Nat.card K) t _ (by omega) hZ
  exact arith_wrap_sharp (Nat.card K) (t + 1) _ _ _ hq2 hr
    (by simpa using hZ') (by simpa using hg2) le_rfl

end Plus

section Minus

variable (n : ℕ) {K : Type} [Field K] [Finite K]

theorem minus_nd' {b c : K} (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    ∀ x : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K, x ≠ 0 →
      ∃ y, polar (quadMinus n K b c) x y ≠ 0 := by
  intro x hx
  by_contra h
  push Not at h
  exact hx ((nondegenerate_polarBilin_quadMinus_of_finite n K hbc).1 x
    (fun y => by simpa using h y))

theorem minus_class_sharp (hn : 4 ≤ n) {b c : K} (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    ∃ g : StatedProj (StatedOmega (ι := Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2) (K := K)
        (StatedQuadMinus n K b c)), g ≠ 1 ∧
      Nat.card {h // IsConj g h} ≤ (Nat.card K ^ 2 + 3) * Nat.card K ^ (4 * n - 8) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  let i2 : Fin (n - 1) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hp := polar_quadMinus n K b c
  have hq := quadMinus_apply n K b c
  have hcoe : ⇑(quadMinus n K b c) = StatedQuadMinus n K b c := coe_quadMinus n K b c
  have hw : Nat.card (Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K) =
      Nat.card K ^ (2 * n - 2) * Nat.card K ^ 2 := by
    rw [Nat.card_fun, ← pow_add]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    congr 1; omega
  obtain ⟨g, hg1, hg2⟩ := exists_class_bound' (Q := quadMinus n K b c) (StatedQuadMinus n K b c)
    hcoe (minus_nd' n hbc)
    (Pi.single (Sum.inl i0) (1 : K)) (Pi.single (Sum.inl i1) (1 : K))
    (Pi.single (Sum.inl i2) (1 : K))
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
  have hq2 : 2 ≤ Nat.card K := Finite.one_lt_card
  have hZ := card_zeros_minus n hbc
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hZ
  have hZ' := zbound_minus (Nat.card K) t _ (by omega) hZ
  exact arith_wrap_sharp (Nat.card K) (t + 1) _ _ _ hq2 hn
    (by simpa using hZ') (by simpa using hg2) le_rfl

end Minus

end CFSG.Applications.LeanEval.FiveTransitive.Siegel

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Open

private theorem card_conj_equiv_s {G H : Type} [Group G] [Group H] (e : G ≃* H) (g : H) :
    Nat.card {h : G // IsConj (e.symm g) h} = Nat.card {h : H // IsConj g h} := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun h => ?_)
  constructor
  · intro hh
    obtain ⟨c, hc⟩ := isConj_iff.mp hh
    refine isConj_iff.mpr ⟨e c, ?_⟩
    have := congrArg e hc
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply] at this
    exact this
  · rintro hh
    obtain ⟨c, hc⟩ := isConj_iff.mp hh
    refine isConj_iff.mpr ⟨e.symm c, ?_⟩
    apply e.injective
    simpa using hc

/-- **(a), sharpened.** A long root element of `PΩ^±(2r, Q)`, `r ≥ 4`, has at most
`(Q²+3)·Q^(4r-8)` conjugates (true value `≈ Q^(4r-6)(1 + 1/(Q²-1))`). -/
theorem exists_small_class_pOmega_sharp {G : Type} [Group G] [Finite G] {t : StatedLieTag}
    (ht : t = .POmegaPlus ∨ t = .POmegaMinus) {r p f : ℕ}
    (hG : StatedClassicalModel G t r p f) :
    ∃ g : G, g ≠ 1 ∧ Nat.card {h : G // IsConj g h} ≤ ((p ^ f) ^ 2 + 3) * (p ^ f) ^ (4 * r - 8) := by
  rcases ht with rfl | rfl
  · obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hG
    have hr : 4 ≤ r := hadm.2.2
    obtain ⟨g, hg1, hg2⟩ := Siegel.plus_class_sharp (K := K) r hr
    refine ⟨e.symm g, fun h => hg1 (by simpa using h), ?_⟩
    rw [card_conj_equiv_s, ← hK]
    exact hg2
  · obtain ⟨hadm, K, _, hfin, hK, b, c, hbc, ⟨e⟩⟩ := hG
    have hr : 4 ≤ r := hadm.2.2
    obtain ⟨g, hg1, hg2⟩ := Siegel.minus_class_sharp (K := K) r hr hbc
    refine ⟨e.symm g, fun h => hg1 (by simpa using h), ?_⟩
    rw [card_conj_equiv_s, ← hK]
    exact hg2

end CFSG.Applications.LeanEval.FiveTransitive
