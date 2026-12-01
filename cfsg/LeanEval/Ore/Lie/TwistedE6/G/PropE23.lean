module

public import LeanEval.Ore.Lie.TwistedE6.G.PropH
public import LeanEval.Ore.Lie.GaussAbstract.PropAbs

/-!
# ²E₆ item I3(C): the long–long edge `2 – 3` (E₆ nodes `α₄ – α₂`), both directions
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LeanEval.Ore.GaussAbstract CFSG.LeanEval.Ore.Chev Polynomial

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)
  {bad : Fin (Tag.rank .F4) → Fin (Tag.rank .F4) → ℕ}

theorem adjRoot_31 : AdjRoot Tag.E6 (nd 3) (nd 1) := by
  have : (Pi.single (nd 3) 1 + Pi.single (nd 1) 1 : Fin Tag.E6.rank → ℤ) ∈ rootFinset Tag.E6 := by
    decide +kernel
  exact mem_rootFinset.1 this

theorem adjRoot_13 : AdjRoot Tag.E6 (nd 1) (nd 3) := adjRoot_comm adjRoot_31

/-- `Φ` of the direction `2 → 3` (new node `3` = `α₂`, existing node `2` = `α₄`) -/
@[expose] def Phi23 (U : fixedGroup k θ) : k := Fjk Tag.E6 k (nd 1) (nd 3) (psiAd U)

theorem H1_23 : ∃ N : k, N ≠ 0 ∧ ∀ (U : fixedGroup k θ) (a s : Apar θ ⟨3, by decide⟩)
    (b : Apar θ ⟨2, by decide⟩), (e6tCore hθ bad).Coord ⟨2, by decide⟩ U b →
      Phi23 ((e6tCore hθ bad).x ⟨3, by decide⟩ a * U * (e6tCore hθ bad).x ⟨3, by decide⟩ (-s)) =
        Phi23 U + (subF θ a) * N * (subF θ b) := by
  have hU := unitStr_simplyLaced (τ := Tag.E6) (Or.inr (Or.inl rfl)) k
  have hne : (nd 1 : Fin Tag.E6.rank) ≠ nd 3 := by decide
  obtain ⟨N, hN, hF⟩ := Fjk_xconj hU hne adjRoot_13
  refine ⟨N, hN, fun U a s b hb => ?_⟩
  have hbu := coord_unt_2 hθ hb
  have ea : psiAd ((e6tCore hθ bad).x ⟨3, by decide⟩ a) = xUnit Tag.E6 k (nd 1) (subF θ a) :=
    psiAd_xx_3 hθ a
  have es : psiAd ((e6tCore hθ bad).x ⟨3, by decide⟩ (-s)) = xUnit Tag.E6 k (nd 1) (-(subF θ s)) :=
    (psiAd_xx_3 hθ (-s)).trans rfl
  unfold Phi23
  rw [psiAd_mul_coe, psiAd_mul_coe, ea, es]
  exact hF (psiAd U) (subF θ a) (subF θ s) _ hbu

theorem H2_23 (U1 : fixedGroup k θ) (bk : Apar θ ⟨2, by decide⟩) (bj : Apar θ ⟨3, by decide⟩)
    (hCk : (e6tCore hθ bad).Coord ⟨2, by decide⟩ U1 bk)
    (hCj : (e6tCore hθ bad).Coord ⟨3, by decide⟩ U1 bj) (hΦ : Phi23 U1 ≠ 0) :
    ∃ B : Finset (fixedFieldE6 θ), B.card ≤ 1 ∧ ∀ w ∉ B, ∀ c : Apar θ ⟨3, by decide⟩,
      (e6tCore hθ bad).Coord ⟨3, by decide⟩
        ((e6tCore hθ bad).y ⟨2, by decide⟩ (-w) *
          (U1 * (e6tCore hθ bad).x ⟨2, by decide⟩ (-bk)) * (e6tCore hθ bad).y ⟨2, by decide⟩ w) c →
      c ≠ 0 := by
  classical
  have hU := unitStr_simplyLaced (τ := Tag.E6) (Or.inr (Or.inl rfl)) k
  have hne : (nd 1 : Fin Tag.E6.rank) ≠ nd 3 := by decide
  have hUk := coord_unt_2 hθ hCk
  have hUj := coord_unt_3 hθ hCj
  obtain ⟨R, hRne, hRd, hReval⟩ := single_y_poly (τ := Tag.E6) (Or.inr (Or.inl rfl)) hU hne adjRoot_13
    hUk hUj hΦ
  obtain ⟨B, hBc, hB⟩ := bad_of_poly_fixed (θ := θ) R hRne hRd
  refine ⟨B, hBc, fun w hw c hc => ?_⟩
  have hcu := coord_unt_3 hθ hc
  have hE := hcu.E
  have h1 : psiAd ((e6tCore hθ bad).y ⟨2, by decide⟩ (-w)) = yUnit Tag.E6 k (nd 3) (-(w : k)) :=
    psiAd_yy_2 hθ (-w)
  have h2 : psiAd ((e6tCore hθ bad).y ⟨2, by decide⟩ w) = yUnit Tag.E6 k (nd 3) (w : k) :=
    psiAd_yy_2 hθ w
  have h3 : psiAd ((e6tCore hθ bad).x ⟨2, by decide⟩ (-bk)) = xUnit Tag.E6 k (nd 3) (-(subF θ bk)) :=
    psiAd_xx_2 hθ (-bk)
  rw [psiAd_mul_coe, psiAd_mul_coe, h1, h2, psiAd_mul_coe, h3] at hE
  unfold Ecoord at hE
  rw [natMat_mul_units, natMat_mul_units] at hE
  have hR := hReval (w : k)
  intro hc0
  apply hB w hw
  rw [← hR]
  have hcz : aKp θ ⟨3, by decide⟩ c = 0 := by rw [hc0]; rfl
  exact hE.trans hcz

/-- **Edge step `2 → 3`** (existing `α₄`, new `α₂`). -/
theorem e6t_edge_23 (hq : 5 ≤ Nat.card (fixedFieldE6 θ)) :
    EdgeStep (e6tCore hθ bad) ⟨3, by decide⟩ ⟨2, by decide⟩ ∅ := by
  intro V T U hV hT hU bk hbk hC _
  obtain ⟨N, hN, hH1⟩ := H1_23 hθ (bad := bad)
  have hjk : (⟨3, by decide⟩ : Fin (Tag.rank .F4)) ≠ ⟨2, by decide⟩ := by decide
  obtain ⟨kk, -, V', T', U', he, hV', hT', hU', hk, hj⟩ :=
    propagate_abs (e6tCore hθ bad) hjk (subF θ) (subF θ) Subtype.val_injective
      Subtype.val_injective (Phi23 (θ := θ)) N hN (fun U a s b hb => hH1 U a s b hb) 1
      (fun U1 bk bj _ hCk hCj hbk hΦ => H2_23 hθ U1 bk bj hCk hCj hΦ)
      (by change 3 ≤ Nat.card (fixedFieldE6 θ); omega)
      (by change 1 + 2 ≤ Nat.card (fixedFieldE6 θ); omega) hV hT hU hbk hC
  exact ⟨kk, V', T', U', he, hV', hT', hU', hk, hj, fun i hi => absurd hi (Finset.notMem_empty i)⟩

/-- `Φ` of the direction `3 → 2` (new node `2` = `α₄`, existing node `3` = `α₂`) -/
@[expose] def Phi32 (U : fixedGroup k θ) : k := Fjk Tag.E6 k (nd 3) (nd 1) (psiAd U)

theorem H1_32 : ∃ N : k, N ≠ 0 ∧ ∀ (U : fixedGroup k θ) (a s : Apar θ ⟨2, by decide⟩)
    (b : Apar θ ⟨3, by decide⟩), (e6tCore hθ bad).Coord ⟨3, by decide⟩ U b →
      Phi32 ((e6tCore hθ bad).x ⟨2, by decide⟩ a * U * (e6tCore hθ bad).x ⟨2, by decide⟩ (-s)) =
        Phi32 U + (subF θ a) * N * (subF θ b) := by
  have hU := unitStr_simplyLaced (τ := Tag.E6) (Or.inr (Or.inl rfl)) k
  have hne : (nd 3 : Fin Tag.E6.rank) ≠ nd 1 := by decide
  obtain ⟨N, hN, hF⟩ := Fjk_xconj hU hne adjRoot_31
  refine ⟨N, hN, fun U a s b hb => ?_⟩
  have hbu := coord_unt_3 hθ hb
  have ea : psiAd ((e6tCore hθ bad).x ⟨2, by decide⟩ a) = xUnit Tag.E6 k (nd 3) (subF θ a) :=
    psiAd_xx_2 hθ a
  have es : psiAd ((e6tCore hθ bad).x ⟨2, by decide⟩ (-s)) = xUnit Tag.E6 k (nd 3) (-(subF θ s)) :=
    (psiAd_xx_2 hθ (-s)).trans rfl
  unfold Phi32
  rw [psiAd_mul_coe, psiAd_mul_coe, ea, es]
  exact hF (psiAd U) (subF θ a) (subF θ s) _ hbu

theorem H2_32 (U1 : fixedGroup k θ) (bk : Apar θ ⟨3, by decide⟩) (bj : Apar θ ⟨2, by decide⟩)
    (hCk : (e6tCore hθ bad).Coord ⟨3, by decide⟩ U1 bk)
    (hCj : (e6tCore hθ bad).Coord ⟨2, by decide⟩ U1 bj) (hΦ : Phi32 U1 ≠ 0) :
    ∃ B : Finset (fixedFieldE6 θ), B.card ≤ 1 ∧ ∀ w ∉ B, ∀ c : Apar θ ⟨2, by decide⟩,
      (e6tCore hθ bad).Coord ⟨2, by decide⟩
        ((e6tCore hθ bad).y ⟨3, by decide⟩ (-w) *
          (U1 * (e6tCore hθ bad).x ⟨3, by decide⟩ (-bk)) * (e6tCore hθ bad).y ⟨3, by decide⟩ w) c →
      c ≠ 0 := by
  classical
  have hU := unitStr_simplyLaced (τ := Tag.E6) (Or.inr (Or.inl rfl)) k
  have hne : (nd 3 : Fin Tag.E6.rank) ≠ nd 1 := by decide
  have hUk := coord_unt_3 hθ hCk
  have hUj := coord_unt_2 hθ hCj
  obtain ⟨R, hRne, hRd, hReval⟩ := single_y_poly (τ := Tag.E6) (Or.inr (Or.inl rfl)) hU hne adjRoot_31
    hUk hUj hΦ
  obtain ⟨B, hBc, hB⟩ := bad_of_poly_fixed (θ := θ) R hRne hRd
  refine ⟨B, hBc, fun w hw c hc => ?_⟩
  have hcu := coord_unt_2 hθ hc
  have hE := hcu.E
  have h1 : psiAd ((e6tCore hθ bad).y ⟨3, by decide⟩ (-w)) = yUnit Tag.E6 k (nd 1) (-(w : k)) :=
    psiAd_yy_3 hθ (-w)
  have h2 : psiAd ((e6tCore hθ bad).y ⟨3, by decide⟩ w) = yUnit Tag.E6 k (nd 1) (w : k) :=
    psiAd_yy_3 hθ w
  have h3 : psiAd ((e6tCore hθ bad).x ⟨3, by decide⟩ (-bk)) = xUnit Tag.E6 k (nd 1) (-(subF θ bk)) :=
    psiAd_xx_3 hθ (-bk)
  rw [psiAd_mul_coe, psiAd_mul_coe, h1, h2, psiAd_mul_coe, h3] at hE
  unfold Ecoord at hE
  rw [natMat_mul_units, natMat_mul_units] at hE
  have hR := hReval (w : k)
  intro hc0
  apply hB w hw
  rw [← hR]
  have hcz : aKp θ ⟨2, by decide⟩ c = 0 := by rw [hc0]; rfl
  exact hE.trans hcz

/-- **Edge step `3 → 2`** (existing `α₂`, new `α₄`). -/
theorem e6t_edge_32 (hq : 5 ≤ Nat.card (fixedFieldE6 θ)) :
    EdgeStep (e6tCore hθ bad) ⟨2, by decide⟩ ⟨3, by decide⟩ ∅ := by
  intro V T U hV hT hU bk hbk hC _
  obtain ⟨N, hN, hH1⟩ := H1_32 hθ (bad := bad)
  have hjk : (⟨2, by decide⟩ : Fin (Tag.rank .F4)) ≠ ⟨3, by decide⟩ := by decide
  obtain ⟨kk, -, V', T', U', he, hV', hT', hU', hk, hj⟩ :=
    propagate_abs (e6tCore hθ bad) hjk (subF θ) (subF θ) Subtype.val_injective
      Subtype.val_injective (Phi32 (θ := θ)) N hN (fun U a s b hb => hH1 U a s b hb) 1
      (fun U1 bk bj _ hCk hCj hbk hΦ => H2_32 hθ U1 bk bj hCk hCj hΦ)
      (by change 3 ≤ Nat.card (fixedFieldE6 θ); omega)
      (by change 1 + 2 ≤ Nat.card (fixedFieldE6 θ); omega) hV hT hU hbk hC
  exact ⟨kk, V', T', U', he, hV', hT', hU', hk, hj, fun i hi => absurd hi (Finset.notMem_empty i)⟩


end CFSG.LeanEval.Ore.TwistedE6Core
