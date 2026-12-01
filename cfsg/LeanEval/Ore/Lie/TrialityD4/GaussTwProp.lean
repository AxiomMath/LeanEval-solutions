module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwX1Poly
public import LeanEval.Ore.Lie.F4.GaussH2Entry
public import LeanEval.Ore.Lie.F4.GaussH2Str
public import LeanEval.Ore.Lie.GaussAbstract.PropAbs

/-!
# ³D₄ item I3(C): propagation `d4t_prop`, concrete instantiation of `propagate_abs`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4
  CFSG.LeanEval.Ore.GaussAbstract CFSG.TauCetiBridge.BigCell CFSG.LieType.Steinberg.Adjoint

open CFSG.LeanEval.Ore.Chev (Fjk AdjRoot idxH idxNegPair eRow rootVec_inl_apply Ay Fmat Emat Ymat Xmat)

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- twisted coordinate `0` gives the untwisted coordinate at `α₂`. -/
theorem coord_unt0 {bad} {U : twistedGroup σ} {b : Apar σ ⟨0, by decide⟩}
    (h : GaussCore.Coord (d4tCore hσ bad) ⟨0, by decide⟩ U b) :
    CFSG.LeanEval.Ore.Chev.Coord d4 K (nd 2) (((U : adjointGroup d4 K) : ModGL d4 K))
      (Apar.toK σ ⟨0, by decide⟩ b) := by
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨((q : adjointGroup d4 K) : ModGL d4 K), rad_mem_unt ⟨0, by decide⟩ hq, ?_⟩
  have e : (d4tCore hσ bad).x ⟨0, by decide⟩ b = xx hσ ⟨0, by decide⟩ b := rfl
  rw [e]
  change (((q * xx hσ ⟨0, by decide⟩ b : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) = _
  rw [Subgroup.coe_mul, Subgroup.coe_mul, xx_zero_end hσ b]

/-- twisted coordinate `1` gives the untwisted coordinate at `α₁`. -/
theorem coord_unt1 {bad} {U : twistedGroup σ} {b : Apar σ ⟨1, by decide⟩}
    (h : GaussCore.Coord (d4tCore hσ bad) ⟨1, by decide⟩ U b) :
    CFSG.LeanEval.Ore.Chev.Coord d4 K (nd 0) (((U : adjointGroup d4 K) : ModGL d4 K))
      (Apar.toK σ ⟨1, by decide⟩ b) := by
  obtain ⟨q, hq, rfl⟩ := h
  have hqr := rad_mem_unt ⟨1, by decide⟩ hq
  have e : (d4tCore hσ bad).x ⟨1, by decide⟩ b = xx hσ ⟨1, by decide⟩ b := rfl
  rw [e]
  have h1 := xx_one_end hσ (b : K)
  set x0 := xUnit d4 K (nd 0) (b : K)
  set x1 := xUnit d4 K (nd 1) (σ (b : K))
  set x3 := xUnit d4 K (nd 3) (σ (σ (b : K)))
  have hn1 : (nd 1 : Fin d4.rank) ≠ nd 0 := by decide
  have hn3 : (nd 3 : Fin d4.rank) ≠ nd 0 := by decide
  refine ⟨((q : adjointGroup d4 K) : ModGL d4 K) *
    (x0 * (x1 * x3) * x0⁻¹), ?_, ?_⟩
  · refine mul_mem hqr ?_
    have := CFSG.LeanEval.Ore.Chev.conj_mem_Rad (CFSG.LeanEval.Ore.Chev.xUnit_mem_levi (K := K) (nd 0) (b : K))
      (mul_mem (CFSG.LeanEval.Ore.Chev.xUnit_mem_Rad (K := K) hn1 (σ (b : K)))
        (CFSG.LeanEval.Ore.Chev.xUnit_mem_Rad (K := K) hn3 (σ (σ (b : K)))))
    exact this
  · change (((q * xx hσ ⟨1, by decide⟩ b : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) = _
    rw [Subgroup.coe_mul, Subgroup.coe_mul, h1]
    show _ = _ * x0
    group

theorem adjRoot_02 : AdjRoot d4 (nd 0) (nd 2) := by
  have : (Pi.single (nd 0) 1 + Pi.single (nd 2) 1 : Fin d4.rank → ℤ) ∈ rootFinset d4 := by
    decide +kernel
  exact mem_rootFinset.1 this

theorem xOp_apply_inl_ne {τ : Tag} {i j : Fin τ.rank} (hji : j ≠ i) (c : K)
    (v : RootModule τ K) : xOp τ K i c v (Sum.inl j) = v (Sum.inl j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]
  | single l r =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    congr 1
    rcases l with m | α
    · rw [xOp, Finsupp.linearCombination_single, one_smul]
      simp [hVec, rootVec_inl_apply]
    · rw [xOp, Finsupp.linearCombination_single, one_smul]
      dsimp only
      split_ifs with h1 h2
      · simp [Finsupp.single_apply]
      · simp [Finsupp.add_apply, hVec, rootVec_inl_apply, Finsupp.single_apply, hji]
      · simp [Finsupp.finset_sum_apply, rootVec_inl_apply, Finsupp.single_apply]

theorem xOp_fix_root {τ : Tag} {i : Fin τ.rank} (c : K) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ)
    (h1 : γ ≠ Pi.single i 1) (h2 : γ ≠ -Pi.single i 1)
    (h3 : ¬ IsRoot τ (γ + Pi.single i 1)) :
    xOp τ K i c (Finsupp.single (Sum.inr ⟨γ, hγ⟩) 1) = Finsupp.single (Sum.inr ⟨γ, hγ⟩) 1 := by
  classical
  have hs : stringUp τ i γ = 0 := by
    obtain ⟨-, hs⟩ := isRoot_add_smul_single_iff hγ i h1 h2
    by_contra hp
    have := (hs 1).2 ⟨by omega, by omega⟩
    exact h3 (by simpa using this)
  rw [xOp, Finsupp.linearCombination_single, one_smul]
  simp only [if_neg h1, if_neg h2, hs]
  simp [CFSG.TauCetiBridge.BigCell.rootVec_eq_single hγ]

theorem Fjk_xfix_left (i : Fin d4.rank) (hi : i = nd 1 ∨ i = nd 3) (c : K) (W : ModGL d4 K) :
    Fjk d4 K (nd 0) (nd 2) (xUnit d4 K i c * W) = Fjk d4 K (nd 0) (nd 2) W := by
  have hne : (nd 0 : Fin d4.rank) ≠ i := by rcases hi with rfl | rfl <;> decide
  unfold Fjk
  rw [dif_pos adjRoot_02, dif_pos adjRoot_02]
  unfold idxH idxNegPair
  rw [eRow, natMat_apply_posEquiv, natMat_apply_posEquiv, Units.val_mul, Module.End.mul_apply,
    coe_xUnit, xOp_apply_inl_ne hne]

theorem Fjk_xfix_right (i : Fin d4.rank) (hi : i = nd 1 ∨ i = nd 3) (c : K) (W : ModGL d4 K) :
    Fjk d4 K (nd 0) (nd 2) (W * xUnit d4 K i c) = Fjk d4 K (nd 0) (nd 2) W := by
  have hne : (nd 0 : Fin d4.rank) ≠ i := by rcases hi with rfl | rfl <;> decide
  unfold Fjk
  rw [dif_pos adjRoot_02, dif_pos adjRoot_02]
  unfold idxH idxNegPair
  rw [eRow, natMat_apply_posEquiv, natMat_apply_posEquiv, Units.val_mul, Module.End.mul_apply,
    coe_xUnit]
  have hγ := IsRoot.neg adjRoot_02
  have key : xOp d4 K i c (Finsupp.single (Sum.inr ⟨-(Pi.single (nd 0) 1 + Pi.single (nd 2) 1), hγ⟩) 1) =
      Finsupp.single (Sum.inr ⟨-(Pi.single (nd 0) 1 + Pi.single (nd 2) 1), hγ⟩) 1 := by
    refine xOp_fix_root c hγ ?_ ?_ ?_
    · intro h
      have h02 : (nd 0 : Fin d4.rank) ≠ nd 2 := by decide
      have := congrFun h (nd 0)
      simp [Pi.single_apply, hne, h02] at this
    · intro h
      have h02 : (nd 0 : Fin d4.rank) ≠ nd 2 := by decide
      have := congrFun h (nd 0)
      simp [Pi.single_apply, hne, h02] at this
    · intro h
      have : (-(Pi.single (nd 0) 1 + Pi.single (nd 2) 1) + Pi.single i 1 : Fin d4.rank → ℤ) ∈
          rootFinset d4 := mem_rootFinset.2 h
      revert this
      rcases hi with rfl | rfl <;> decide +kernel
  rw [key]

theorem xUnit_commute_outer {a b : Fin d4.rank} (ha : a ≠ nd 2) (hb : b ≠ nd 2) (hab : a ≠ b)
    (c d : K) : Commute (xUnit d4 K a c) (xUnit d4 K b d) := by
  have := commute_xPar_outer (K := K) ha hb hab (Or.inl rfl) (Or.inl rfl) c d
  simp only [one_smul, xPar_simple, eltElement_simpleRoot] at this
  exact this.map (adjointGroup d4 K).subtype

/-- the functional `Φ` of direction `0 → 1`: the entry `(h_{α₁}, e_{-(α₁+α₂)})` -/
@[expose] def Phi01 (U : twistedGroup σ) : K :=
  Fjk d4 K (nd 0) (nd 2) (((U : adjointGroup d4 K)) : ModGL d4 K)

theorem H1_01 {bad} : ∃ N : K, N ≠ 0 ∧ ∀ (U : twistedGroup σ) (a s : K) (b : Apar σ ⟨0, by decide⟩),
    GaussCore.Coord (d4tCore hσ bad) ⟨0, by decide⟩ U b →
      Phi01 ((d4tCore hσ bad).x ⟨1, by decide⟩ a * U * (d4tCore hσ bad).x ⟨1, by decide⟩ (-s)) =
        Phi01 U + a * N * Apar.toK σ ⟨0, by decide⟩ b := by
  have hU := CFSG.LeanEval.Ore.Chev.unitStr_simplyLaced (τ := d4) (Or.inl rfl) K
  have hne : (nd 0 : Fin d4.rank) ≠ nd 2 := by decide
  obtain ⟨N, hN, hF⟩ := CFSG.LeanEval.Ore.Chev.Fjk_xconj hU hne adjRoot_02
  refine ⟨N, hN, fun U a s b hb => ?_⟩
  have hbu := coord_unt0 hσ hb
  have e1 := xx_one_end hσ a
  have e2 := xx_one_end hσ (-s)
  have eu : (d4tCore hσ bad).x ⟨1, by decide⟩ a = xx hσ ⟨1, by decide⟩ a := rfl
  have ev : (d4tCore hσ bad).x ⟨1, by decide⟩ (-s) = xx hσ ⟨1, by decide⟩ (-s) := rfl
  rw [eu, ev]
  unfold Phi01
  simp only [Subgroup.coe_mul]
  rw [e1, e2]
  have c01 := xUnit_commute_outer (K := K) (a := nd 0) (b := nd 1) (by decide) (by decide) (by decide) a (σ a)
  have c03 := xUnit_commute_outer (K := K) (a := nd 0) (b := nd 3) (by decide) (by decide) (by decide) a (σ (σ a))
  set Ux : ModGL d4 K := ((U : adjointGroup d4 K) : ModGL d4 K) with hUx
  set x0 := xUnit d4 K (nd 0) a
  set x1 := xUnit d4 K (nd 1) (σ a)
  set x3 := xUnit d4 K (nd 3) (σ (σ a))
  have hc : x0 * x1 * x3 = x1 * x3 * x0 := by
    calc x0 * x1 * x3 = x1 * x0 * x3 := by rw [c01.eq]
      _ = x1 * (x0 * x3) := mul_assoc _ _ _
      _ = x1 * (x3 * x0) := by rw [c03.eq]
      _ = x1 * x3 * x0 := (mul_assoc _ _ _).symm
  set y0 := xUnit d4 K (nd 0) (-s)
  set y1 := xUnit d4 K (nd 1) (σ (-s))
  set y3 := xUnit d4 K (nd 3) (σ (σ (-s)))
  have hF' := hF Ux a s (Apar.toK σ ⟨0, by decide⟩ b) hbu
  have e : x0 * x1 * x3 * Ux * (y0 * y1 * y3) = x1 * (x3 * ((x0 * Ux * y0) * y1) * y3) := by
    rw [hc]; group
  rw [e, Fjk_xfix_left (nd 1) (Or.inl rfl), Fjk_xfix_right (nd 3) (Or.inr rfl),
    Fjk_xfix_left (nd 3) (Or.inr rfl), Fjk_xfix_right (nd 1) (Or.inl rfl)]
  exact hF'

open Polynomial in
theorem bad_of_poly [Finite K] (R : K[X]) (hR : R ≠ 0) (hd : R.natDegree ≤ 1) :
    ∃ B : Finset (fixedField σ), B.card ≤ 1 ∧ ∀ w ∉ B, R.eval (w : K) ≠ 0 := by
  classical
  haveI : Fintype (fixedField σ) := Fintype.ofFinite _
  refine ⟨Finset.univ.filter fun w : fixedField σ => R.eval (w : K) = 0, ?_, fun w hw => ?_⟩
  · calc _ ≤ R.roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun w : fixedField σ => (w : K)) (fun w hw => ?_) ?_
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
            simp [Multiset.mem_toFinset, mem_roots hR, hw]
          · intro a _ b _ h; exact Subtype.ext h
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := card_roots' R
      _ ≤ 1 := hd
  · simpa using hw

open Polynomial in
theorem H2_01 [Finite K] {bad} (U1 : twistedGroup σ) (bk : Apar σ ⟨0, by decide⟩)
    (bj : Apar σ ⟨1, by decide⟩) (hbk : bk ≠ 0)
    (hCk : GaussCore.Coord (d4tCore hσ bad) ⟨0, by decide⟩ U1 bk)
    (hCj : GaussCore.Coord (d4tCore hσ bad) ⟨1, by decide⟩ U1 bj) (hΦ : Phi01 U1 ≠ 0) :
    ∃ B : Finset (fixedField σ), B.card ≤ 1 ∧ ∀ w ∉ B, ∀ c : Apar σ ⟨1, by decide⟩,
      GaussCore.Coord (d4tCore hσ bad) ⟨1, by decide⟩
        ((d4tCore hσ bad).y ⟨0, by decide⟩ (-w) *
          (U1 * (d4tCore hσ bad).x ⟨0, by decide⟩ (-bk)) * (d4tCore hσ bad).y ⟨0, by decide⟩ w) c →
      c ≠ 0 := by
  classical
  set D := d4tCore hσ bad with hD
  have hk1 : (⟨1, by decide⟩ : Fin (Tag.rank .G2)) ≠ ⟨0, by decide⟩ := by decide
  have hU := CFSG.LeanEval.Ore.Chev.unitStr_simplyLaced (τ := d4) (Or.inl rfl) K
  have hne : (nd 0 : Fin d4.rank) ≠ nd 2 := by decide
  have hUk := coord_unt0 hσ hCk
  have hUj := coord_unt1 hσ hCj
  obtain ⟨q1, hq1r, hU1⟩ := hCk
  have hUq : U1 * D.x ⟨0, by decide⟩ (-bk) = q1 := by
    rw [hU1, mul_assoc, ← D.x_add, add_neg_cancel, D.x_zero, mul_one]
  have hCjq : D.Coord ⟨1, by decide⟩ q1 bj := by
    have := GaussCore.Coord.mul_x (C := D) hk1.symm hCj (-bk)
    rwa [hUq] at this
  rw [hUq]
  have hEq := coordT_E hσ ⟨1, by decide⟩ hCjq
  -- the matrix of `q1`
  have hq1 : ((q1 : adjointGroup d4 K) : ModGL d4 K) =
      ((U1 : adjointGroup d4 K) : ModGL d4 K) * xUnit d4 K (nd 2) (-(Apar.toK σ ⟨0, by decide⟩ bk)) := by
    have := congrArg (fun g : twistedGroup σ => ((g : adjointGroup d4 K) : ModGL d4 K)) hUq
    simp only [Subgroup.coe_mul] at this
    rw [← this]
    have e : D.x ⟨0, by decide⟩ (-bk) = xx hσ ⟨0, by decide⟩ (-bk) := rfl
    rw [e, xx_zero_end hσ (-bk)]
    rfl
  obtain ⟨Nc, hNc, hcol⟩ := (CFSG.LeanEval.Ore.Chev.Fmat_col_neg hU hne).1 adjRoot_02
  obtain ⟨N2, hN2, hent⟩ := CFSG.LeanEval.Ore.Chev.entry_mul_xk_neg hU hne adjRoot_02
  have hentry := hent _ _ _ hUk hUj
  obtain ⟨R, hRd, hReval, hR0, hR1⟩ := CFSG.LeanEval.Ore.Chev.y_conj_coord_poly (τ := d4) (K := K)
    (k := nd 2) (i := nd 0) hne
    (natMat d4 K (((q1 : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)))
  have hR0' : R.coeff 0 = Apar.toK σ ⟨1, by decide⟩ bj := by
    rw [hR0, ← hEq]; rfl
  have hQ : natMat d4 K (((q1 : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)) =
      natMat d4 K ((((U1 : adjointGroup d4 K) : ModGL d4 K) *
        xUnit d4 K (nd 2) (-(Apar.toK σ ⟨0, by decide⟩ bk)) : ModGL d4 K) :
          Module.End K (RootModule d4 K)) := by rw [hq1]
  have hR1' : R.coeff 1 = Nc * (Phi01 U1 - Apar.toK σ ⟨0, by decide⟩ bk * N2 *
      Apar.toK σ ⟨1, by decide⟩ bj) := by
    have hΦ' : Phi01 U1 = Fjk d4 K (nd 0) (nd 2) (((U1 : adjointGroup d4 K)) : ModGL d4 K) := rfl
    rw [hR1, hQ, hΦ', ← hentry]
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hcol, CFSG.LeanEval.Ore.Chev.Fmat_row_h hne, zero_mul, Finset.sum_const_zero, sub_zero]
    simp [mul_comm]
  have hRne : R ≠ 0 := by
    intro h0
    by_cases hb : Apar.toK σ ⟨1, by decide⟩ bj = 0
    · have : R.coeff 1 = Nc * Phi01 U1 := by rw [hR1', hb]; ring
      rw [h0, coeff_zero] at this
      exact mul_ne_zero hNc hΦ this.symm
    · rw [h0, coeff_zero] at hR0'
      exact hb hR0'.symm
  obtain ⟨B, hBc, hB⟩ := bad_of_poly (σ := σ) R hRne (hRd.trans ddeg_d4_le_one)
  refine ⟨B, hBc, fun w hw c hc => ?_⟩
  have h1 := coordT_E hσ ⟨1, by decide⟩ hc
  have h2 := ecoord_y_conj hσ w q1
  have h3 := hReval (w : K)
  intro hc0
  apply hB w hw
  rw [← h3, ← h2]
  exact h1.trans (by rw [hc0]; rfl)

theorem card_K_ge [Finite K] : Nat.card (fixedField σ) ≤ Nat.card K :=
  Nat.card_le_card_of_injective (fun x : fixedField σ => (x : K)) Subtype.val_injective

/-- **Propagation, direction `0 → 1`.** -/
theorem d4t_prop_0 [Finite K] {bad} (hq : 4 ≤ Nat.card (fixedField σ))
    {V T U : twistedGroup σ} (hV : V ∈ Neg) (hT : T ∈ Tor hσ) (hU : U ∈ Pos)
    {b : Apar σ ⟨0, by decide⟩} (hb : b ≠ 0)
    (hC : GaussCore.Coord (d4tCore hσ bad) ⟨0, by decide⟩ U b) :
    ∃ kk : twistedGroup σ, ∃ V' T' U' : twistedGroup σ,
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg ∧ T' ∈ Tor hσ ∧ U' ∈ Pos ∧
      ∀ k' : Fin (Tag.rank .G2), ∃ b' : Apar σ k', b' ≠ 0 ∧
        GaussCore.Coord (d4tCore hσ bad) k' U' b' := by
  classical
  obtain ⟨N, hN, hH1⟩ := H1_01 (σ := σ) hσ (bad := bad)
  have hk1 : (⟨1, by decide⟩ : Fin (Tag.rank .G2)) ≠ ⟨0, by decide⟩ := by decide
  have hKq := card_K_ge (σ := σ)
  obtain ⟨kk, -, V', T', U', he, hV', hT', hU', ⟨b0, hb0, hC0⟩, ⟨b1, hb1, hC1⟩⟩ :=
    propagate_abs (d4tCore hσ bad) hk1 (RingHom.id K) (fixedField σ).subtype
      Function.injective_id Subtype.val_injective (Phi01 (σ := σ)) N hN
      (fun U a s b hb => hH1 U a s b hb)
      1 (fun U1 bk bj _ hCk hCj hbk hΦ => H2_01 hσ U1 bk bj hbk hCk hCj hΦ)
      (by change 3 ≤ Nat.card K; omega) (by change 1 + 2 ≤ Nat.card (fixedField σ); omega)
      hV hT hU hb hC
  refine ⟨kk, V', T', U', he, hV', hT', hU', fun k' => ?_⟩
  rcases k' with ⟨_ | _ | n, hn⟩
  · exact ⟨b0, hb0, hC0⟩
  · exact ⟨b1, hb1, hC1⟩
  · have : Tag.rank .G2 = 2 := rfl
    omega

theorem adjRoot_20 : AdjRoot d4 (nd 2) (nd 0) := CFSG.LeanEval.Ore.Chev.adjRoot_comm adjRoot_02

/-- the functional `Φ` of direction `1 → 0`: the entry `(h_{α₂}, e_{-(α₂+α₁)})` -/
@[expose] def Phi10 (U : twistedGroup σ) : K :=
  Fjk d4 K (nd 2) (nd 0) (((U : adjointGroup d4 K)) : ModGL d4 K)

theorem natMat_xfix_right_20 (i : Fin d4.rank) (hi : i = nd 1 ∨ i = nd 3) (c : K) (W : ModGL d4 K) :
    natMat d4 K ((W * xUnit d4 K i c : ModGL d4 K) : Module.End K (RootModule d4 K))
        (idxH (nd 2)) (idxNegPair (nd 2) (nd 0) adjRoot_20) =
      natMat d4 K (W : Module.End K (RootModule d4 K))
        (idxH (nd 2)) (idxNegPair (nd 2) (nd 0) adjRoot_20) := by
  unfold idxH idxNegPair
  rw [eRow, natMat_apply_posEquiv, natMat_apply_posEquiv, Units.val_mul, Module.End.mul_apply,
    coe_xUnit]
  have hγ := IsRoot.neg adjRoot_20
  have h02 : (nd 0 : Fin d4.rank) ≠ nd 2 := by decide
  have key : xOp d4 K i c (Finsupp.single (Sum.inr ⟨-(Pi.single (nd 2) 1 + Pi.single (nd 0) 1), hγ⟩) 1) =
      Finsupp.single (Sum.inr ⟨-(Pi.single (nd 2) 1 + Pi.single (nd 0) 1), hγ⟩) 1 := by
    have hne : (nd 0 : Fin d4.rank) ≠ i := by rcases hi with rfl | rfl <;> decide
    refine xOp_fix_root c hγ ?_ ?_ ?_
    · intro h
      have := congrFun h (nd 0)
      simp [Pi.single_apply, hne, h02, h02.symm] at this
    · intro h
      have := congrFun h (nd 0)
      simp [Pi.single_apply, hne, h02, h02.symm] at this
    · intro h
      have : (-(Pi.single (nd 2) 1 + Pi.single (nd 0) 1) + Pi.single i 1 : Fin d4.rank → ℤ) ∈
          rootFinset d4 := mem_rootFinset.2 h
      revert this
      rcases hi with rfl | rfl <;> decide +kernel
  rw [key]

theorem H1_10 {bad} : ∃ N : K, N ≠ 0 ∧ ∀ (U : twistedGroup σ) (a s : fixedField σ) (b : Apar σ ⟨1, by decide⟩),
    GaussCore.Coord (d4tCore hσ bad) ⟨1, by decide⟩ U b →
      Phi10 ((d4tCore hσ bad).x ⟨0, by decide⟩ a * U * (d4tCore hσ bad).x ⟨0, by decide⟩ (-s)) =
        Phi10 U + (a : K) * N * Apar.toK σ ⟨1, by decide⟩ b := by
  have hU := CFSG.LeanEval.Ore.Chev.unitStr_simplyLaced (τ := d4) (Or.inl rfl) K
  have hne : (nd 2 : Fin d4.rank) ≠ nd 0 := by decide
  obtain ⟨N, hN, hF⟩ := CFSG.LeanEval.Ore.Chev.Fjk_xconj hU hne adjRoot_20
  refine ⟨N, hN, fun U a s b hb => ?_⟩
  have hbu := coord_unt1 hσ hb
  have e1 := xx_zero_end hσ a
  have e2 := xx_zero_end hσ (-s)
  have eu : (d4tCore hσ bad).x ⟨0, by decide⟩ a = xx hσ ⟨0, by decide⟩ a := rfl
  have ev : (d4tCore hσ bad).x ⟨0, by decide⟩ (-s) = xx hσ ⟨0, by decide⟩ (-s) := rfl
  rw [eu, ev]
  unfold Phi10
  simp only [Subgroup.coe_mul]
  rw [e1, e2]
  exact hF _ (a : K) (s : K) _ hbu

theorem coe_q1_short (b : K) (U1 q1 : twistedGroup σ)
    (h : U1 * xx hσ ⟨1, by decide⟩ (-b : K) = q1) :
    ((q1 : adjointGroup d4 K) : ModGL d4 K) =
      ((((U1 : adjointGroup d4 K) : ModGL d4 K) * xUnit d4 K (nd 0) (-b)) *
        xUnit d4 K (nd 1) (-σ b)) * xUnit d4 K (nd 3) (-σ (σ b)) := by
  have := congrArg (fun g : twistedGroup σ => ((g : adjointGroup d4 K) : ModGL d4 K)) h
  simp only [Subgroup.coe_mul] at this
  rw [← this, xx_one_end hσ (-b), map_neg, map_neg]
  simp only [mul_assoc]

theorem H2_10 [Finite K] {bad} (q : ℕ) (hq : 4 ≤ q) (hqc : Nat.card (fixedField σ) = q)
    (hKq3 : Nat.card K = q ^ 3)
    (hFr : ∀ c, σ c = c ^ q) (U1 : twistedGroup σ) (bk : Apar σ ⟨1, by decide⟩)
    (bj : Apar σ ⟨0, by decide⟩) (hbk : bk ≠ 0)
    (hCk : GaussCore.Coord (d4tCore hσ bad) ⟨1, by decide⟩ U1 bk)
    (hCj : GaussCore.Coord (d4tCore hσ bad) ⟨0, by decide⟩ U1 bj) (hΦ : Phi10 U1 ≠ 0) :
    ∃ B : Finset K, B.card ≤ 2 * (1 + q + q ^ 2) ∧ ∀ w ∉ B, ∀ c : Apar σ ⟨0, by decide⟩,
      GaussCore.Coord (d4tCore hσ bad) ⟨0, by decide⟩
        ((d4tCore hσ bad).y ⟨1, by decide⟩ (-w) *
          (U1 * (d4tCore hσ bad).x ⟨1, by decide⟩ (-bk)) * (d4tCore hσ bad).y ⟨1, by decide⟩ w) c →
      c ≠ 0 := by
  classical
  set D := d4tCore hσ bad with hD
  have hk1 : (⟨0, by decide⟩ : Fin (Tag.rank .G2)) ≠ ⟨1, by decide⟩ := by decide
  have hU := CFSG.LeanEval.Ore.Chev.unitStr_simplyLaced (τ := d4) (Or.inl rfl) K
  have hne : (nd 2 : Fin d4.rank) ≠ nd 0 := by decide
  have hUk := coord_unt1 hσ hCk
  have hUj := coord_unt0 hσ hCj
  obtain ⟨q1, hq1r, hU1⟩ := hCk
  have hUq : U1 * D.x ⟨1, by decide⟩ (-bk) = q1 := by
    rw [hU1, mul_assoc, ← D.x_add, add_neg_cancel, D.x_zero, mul_one]
  have hCjq : D.Coord ⟨0, by decide⟩ q1 bj := by
    have := GaussCore.Coord.mul_x (C := D) hk1.symm hCj (-bk)
    rwa [hUq] at this
  rw [hUq]
  have hEq := coordT_E hσ ⟨0, by decide⟩ hCjq
  have hq1 : ((q1 : adjointGroup d4 K) : ModGL d4 K) =
      ((((U1 : adjointGroup d4 K) : ModGL d4 K) * xUnit d4 K (nd 0) (-(Apar.toK σ ⟨1, by decide⟩ bk))) *
        xUnit d4 K (nd 1) (-σ (Apar.toK σ ⟨1, by decide⟩ bk))) *
        xUnit d4 K (nd 3) (-σ (σ (Apar.toK σ ⟨1, by decide⟩ bk))) :=
    coe_q1_short hσ (Apar.toK σ ⟨1, by decide⟩ bk) U1 q1 hUq
  obtain ⟨Nc, hNc, hcol⟩ := (CFSG.LeanEval.Ore.Chev.Fmat_col_neg hU hne).1 adjRoot_20
  obtain ⟨N2, hN2, hent⟩ := CFSG.LeanEval.Ore.Chev.entry_mul_xk_neg hU hne adjRoot_20
  have hentry := hent _ _ _ hUk hUj
  set Q := natMat d4 K (((q1 : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)) with hQdef
  have hQγ : Q (idxH (nd 2)) (idxNegPair (nd 2) (nd 0) adjRoot_20) =
      Phi10 U1 - Apar.toK σ ⟨1, by decide⟩ bk * N2 * Apar.toK σ ⟨0, by decide⟩ bj := by
    rw [hQdef, hq1, natMat_xfix_right_20 _ (Or.inr rfl), natMat_xfix_right_20 _ (Or.inl rfl)]
    exact hentry
  have hQr : Q (idxH (nd 2)) (CFSG.LeanEval.Ore.Chev.idxNeg (nd 2)) = Apar.toK σ ⟨0, by decide⟩ bj := by
    rw [← hEq]; rfl
  have hlin : (Q * Fmat d4 K (nd 0) - Fmat d4 K (nd 0) * Q) (idxH (nd 2))
      (CFSG.LeanEval.Ore.Chev.idxNeg (nd 2)) =
      Nc * (Phi10 U1 - Apar.toK σ ⟨1, by decide⟩ bk * N2 * Apar.toK σ ⟨0, by decide⟩ bj) := by
    rw [← hQγ, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hcol, CFSG.LeanEval.Ore.Chev.Fmat_row_h hne, zero_mul, Finset.sum_const_zero, sub_zero]
    simp [mul_comm]
  have hK5 : 5 ≤ Nat.card K := by
    rw [hKq3]; nlinarith [Nat.mul_le_mul hq hq]
  have hP : Rpoly Q (idxH (nd 2)) (CFSG.LeanEval.Ore.Chev.idxNeg (nd 2)) ≠ 0 := by
    refine Rpoly_ne_zero_gen hK5 0 Q _ ?_
    by_cases hb : Apar.toK σ ⟨0, by decide⟩ bj = 0
    · right
      show (Q * Fmat d4 K (nd 0) - Fmat d4 K (nd 0) * Q) _ _ ≠ 0
      rw [hlin, hb]
      simpa using mul_ne_zero hNc hΦ
    · left; rw [hQr]; exact hb
  obtain ⟨B, hBc, hB⟩ := bad_set_Ppoly_d (σ := σ) q 2 (by omega) (by omega) hFr _ hP
    (degreeOf_Rpoly Q _ _)
  refine ⟨B, hBc, fun w hw c hc => ?_⟩
  have h1 := coordT_E hσ ⟨0, by decide⟩ hc
  have h2 := natMat_conj_y1 hσ q1 w
  have h3 := eval_Ppoly Q (idxH (nd 2)) (CFSG.LeanEval.Ore.Chev.idxNeg (nd 2)) ![w, σ w, σ (σ w)]
  intro hc0
  apply hB w hw
  rw [eval_Rpoly_eq, h3]
  have : Ecoordt ⟨0, by decide⟩ (D.y ⟨1, by decide⟩ (-w) * q1 * D.y ⟨1, by decide⟩ w) =
      ((Ymat (nd 0) (-w) * Ymat (nd 1) (-σ w) * Ymat (nd 3) (-σ (σ w))) * Q *
        (Ymat (nd 0) w * Ymat (nd 1) (σ w) * Ymat (nd 3) (σ (σ w)))) (idxH (nd 2))
          (CFSG.LeanEval.Ore.Chev.idxNeg (nd 2)) := by
    show Ecoordt ⟨0, by decide⟩ (yy hσ ⟨1, by decide⟩ (-w) * q1 * yy hσ ⟨1, by decide⟩ w) = _
    unfold Ecoordt
    rw [h2]; rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [← this, h1, hc0]
  rfl

/-- **Propagation, direction `1 → 0`.** -/
theorem d4t_prop_1 [Finite K] {bad} (hq : 4 ≤ Nat.card (fixedField σ))
    (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hKc : Nat.card K = Nat.card (fixedField σ) ^ 3)
    {V T U : twistedGroup σ} (hV : V ∈ Neg) (hT : T ∈ Tor hσ) (hU : U ∈ Pos)
    {b : Apar σ ⟨1, by decide⟩} (hb : b ≠ 0)
    (hC : GaussCore.Coord (d4tCore hσ bad) ⟨1, by decide⟩ U b) :
    ∃ kk : twistedGroup σ, ∃ V' T' U' : twistedGroup σ,
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg ∧ T' ∈ Tor hσ ∧ U' ∈ Pos ∧
      ∀ k' : Fin (Tag.rank .G2), ∃ b' : Apar σ k', b' ≠ 0 ∧
        GaussCore.Coord (d4tCore hσ bad) k' U' b' := by
  classical
  obtain ⟨N, hN, hH1⟩ := H1_10 (σ := σ) hσ (bad := bad)
  have hk0 : (⟨0, by decide⟩ : Fin (Tag.rank .G2)) ≠ ⟨1, by decide⟩ := by decide
  set q := Nat.card (fixedField σ) with hqdef
  have hcube : 2 * (1 + q + q ^ 2) + 2 ≤ q ^ 3 := by nlinarith
  obtain ⟨kk, -, V', T', U', he, hV', hT', hU', ⟨b0, hb0, hC0⟩, ⟨b1, hb1, hC1⟩⟩ :=
    propagate_abs (d4tCore hσ bad) hk0 (fixedField σ).subtype (RingHom.id K)
      Subtype.val_injective Function.injective_id (Phi10 (σ := σ)) N hN
      (fun U a s b hb => hH1 U a s b hb)
      (2 * (1 + q + q ^ 2))
      (fun U1 bk bj _ hCk hCj hbk hΦ => H2_10 hσ q (by omega) rfl hKc hFr U1 bk bj hbk hCk hCj hΦ)
      (by change 3 ≤ Nat.card (fixedField σ); omega)
      (by change 2 * (1 + q + q ^ 2) + 2 ≤ Nat.card K; omega)
      hV hT hU hb hC
  refine ⟨kk, V', T', U', he, hV', hT', hU', fun k' => ?_⟩
  rcases k' with ⟨_ | _ | n, hn⟩
  · exact ⟨b1, hb1, hC1⟩
  · exact ⟨b0, hb0, hC0⟩
  · have : Tag.rank .G2 = 2 := rfl
    omega

/-- **Propagation** (item I3(C)): one nonzero simple coordinate gives both. -/
theorem d4t_prop_all [Finite K] {bad} (hq : 4 ≤ Nat.card (fixedField σ))
    (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hKc : Nat.card K = Nat.card (fixedField σ) ^ 3)
    {V T U : twistedGroup σ} (hV : V ∈ Neg) (hT : T ∈ Tor hσ) (hU : U ∈ Pos)
    {k : Fin (Tag.rank .G2)} {b : Apar σ k} (hb : b ≠ 0)
    (hC : GaussCore.Coord (d4tCore hσ bad) k U b) :
    ∃ kk : twistedGroup σ, ∃ V' T' U' : twistedGroup σ,
      kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ V' ∈ Neg ∧ T' ∈ Tor hσ ∧ U' ∈ Pos ∧
      ∀ k' : Fin (Tag.rank .G2), ∃ b' : Apar σ k', b' ≠ 0 ∧
        GaussCore.Coord (d4tCore hσ bad) k' U' b' := by
  rcases k with ⟨_ | _ | n, hn⟩
  · exact d4t_prop_0 hσ (by omega) hV hT hU hb hC
  · exact d4t_prop_1 hσ hq hFr hKc hV hT hU hb hC
  · have : Tag.rank .G2 = 2 := rfl
    omega

end CFSG.LeanEval.Ore.TrialityD4Core
