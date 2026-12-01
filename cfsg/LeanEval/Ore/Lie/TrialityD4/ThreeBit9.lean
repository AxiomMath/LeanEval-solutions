module

public import LeanEval.Ore.Lie.TrialityD4.ThreeBit8

/-!
# ³D₄(3) bit route, P4d: the pivot at the short node
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem CFSG.LieType.Universal
  CFSG.LieType.SpecialLinear CFSG.ClassicalInvolution.G2D4Models

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

include hσ in
/-- the torus element `ttα a ttβ w` scales the short root group by `Sβ a w` -/
theorem conj_xx_short (a : (fixedField σ)ˣ) (w : Kˣ) :
    ∃ s : Kˣ, (s : K) = Sβ σ a w ∧ ∀ c : K,
      (ttα hσ a * ttβ hσ w) * xx hσ ⟨1, by decide⟩ c * (ttα hσ a * ttβ hσ w)⁻¹ =
        xx hσ ⟨1, by decide⟩ ((s : K) * c) := by
  obtain ⟨-, ⟨s, hs, hC⟩⟩ := tt_scalars hσ a w
  refine ⟨s, hs, fun c => ?_⟩
  have := hC (uSL c)
  rw [glConjSL_diag_uSL] at this
  exact this

include hσ in
theorem resolve_bad (hq3 : Nat.card (fixedField σ) = 3) (hFr : ∀ c, σ c = c ^ 3)
    (hcard : Nat.card K = 27) (hne : (-1 : K) ≠ 1) {V u : twistedGroup σ}
    {a : (fixedField σ)ˣ} {w : Kˣ} (ha : a = -1) (hV : V ∈ Neg (σ := σ)) (hu : u ∈ Pos (σ := σ)) :
    GoodCell hσ (V * (ttα hσ a * ttβ hσ w) * u) := by
  rcases Sα_bad hFr hcard hq3 ha w with h1 | hm1
  · obtain ⟨l, hl⟩ := exists_Nm_neg_one hFr hcard hne
    have hSl : Sα σ a (l * w) = -1 := by rw [Sα_mul, h1, hl]; simp
    have key : ∀ V' u' : twistedGroup σ, V' ∈ Neg (σ := σ) → u' ∈ Pos (σ := σ) →
        GoodCell hσ (V' * (ttα hσ a * ttβ hσ (l * w)) * u') :=
      fun V' u' hV' hu' => resolve_alpha hσ ha hSl hV' hu'
    have hT := ttα_ttβ_mem hσ a w
    have eR : (ttα hσ a * ttβ hσ w) * ttβ hσ l = ttα hσ a * ttβ hσ (l * w) := by
      rw [mul_assoc, ttβ_mul, mul_comm w l]
    have eL : ttβ hσ l * (ttα hσ a * ttβ hσ w) = ttα hσ a * ttβ hσ (l * w) := by
      rw [← mul_assoc, ttβ_comm_ttα hσ a l, mul_assoc, ttβ_mul]
    -- the case of a nonzero `X_β`-coordinate of `u`
    have caseB : ∀ (V1 q : twistedGroup σ) (b : Apar σ ⟨1, by decide⟩),
        V1 ∈ Neg (σ := σ) → q ∈ Rad (σ := σ) ⟨1, by decide⟩ → b ≠ 0 →
        GoodCell hσ (V1 * (ttα hσ a * ttβ hσ w) * (q * xx hσ ⟨1, by decide⟩ b)) := by
      intro V1 q b hV1 hq hb
      obtain ⟨s, V', hV', u', hu', hfl⟩ :=
        flip_pos_to hσ ⟨1, by decide⟩ hV1 hT hq hb rfl l
      refine GoodCell.of_conj hσ (yy hσ ⟨1, by decide⟩ s) hfl ?_
      have : V' * ((ttα hσ a * ttβ hσ w) * tt hσ ⟨1, by decide⟩ l) * u' =
          V' * (ttα hσ a * ttβ hσ (l * w)) * u' := by
        rw [← eR]; rfl
      rw [this]
      exact key V' u' hV' hu'
    have caseC : ∀ (V1 n u1 : twistedGroup σ) (c : Apar σ ⟨1, by decide⟩),
        V1 ∈ Neg (σ := σ) → u1 ∈ Pos (σ := σ) → n ∈ NegRad (σ := σ) ⟨1, by decide⟩ → c ≠ 0 →
        V1 = yy hσ ⟨1, by decide⟩ c * n →
        GoodCell hσ (V1 * (ttα hσ a * ttβ hσ w) * u1) := by
      intro V1 n u1 c hV1 hu1 hn hc hVe
      obtain ⟨s, V', hV', u', hu', hfl⟩ :=
        flip_neg_to hσ ⟨1, by decide⟩ hV1 hT hu1 hc hn hVe l
      refine GoodCell.of_conj hσ (xx hσ ⟨1, by decide⟩ s) hfl ?_
      have : V' * (tt hσ ⟨1, by decide⟩ l * (ttα hσ a * ttβ hσ w)) * u' =
          V' * (ttα hσ a * ttβ hσ (l * w)) * u' := by
        rw [← eL]; rfl
      rw [this]
      exact key V' u' hV' hu'
    obtain ⟨c, n, hn, hVe⟩ := FieldsB.neg_decomp hσ ⟨1, by decide⟩ hV
    by_cases hc : c = 0
    · subst hc
      rw [yy_zero, one_mul] at hVe
      subst hVe
      obtain ⟨q, hq, b, hue⟩ := FieldsB.pos_decomp hσ ⟨1, by decide⟩ hu
      by_cases hb : b = 0
      · subst hb
        rw [xx_zero, mul_one] at hue
        subst hue
        -- create a nonzero `X_β`-coordinate by conjugating with `xx(1)`
        obtain ⟨sB, hsB, hconj⟩ := conj_xx_short hσ a w
        have hsBne : (sB : K) ≠ 1 := by
          rw [hsB]
          intro h
          have h2 : ((a : fixedField σ) : K)⁻¹ * (w : K) ^ 2 = 1 := h
          have ha' : ((a : fixedField σ) : K) = -1 := by rw [ha]; exact coe_neg_one_unit
          rw [ha'] at h2
          have h3 : ((w : K) ^ 2) ^ 13 = 1 := by
            rw [← pow_mul]; exact pow26 hcard w
          have h4 : (w : K) ^ 2 = -1 := by
            have : (-1 : K)⁻¹ = -1 := by simp
            rw [this] at h2
            linear_combination -h2
          rw [h4] at h3
          norm_num at h3
          exact hne (by linear_combination h3)
        set T := ttα hσ a * ttβ hσ w with hTdef
        set s' : Apar σ ⟨1, by decide⟩ := ((sB : K))⁻¹ with hs'
        set x := xx hσ ⟨1, by decide⟩ (1 : Apar σ ⟨1, by decide⟩) with hx
        have hsB0 : (sB : K) ≠ 0 := sB.ne_zero
        have hTx : T * xx hσ ⟨1, by decide⟩ s' * T⁻¹ = x := by
          have h := hconj ((sB : K)⁻¹)
          rw [mul_inv_cancel₀ hsB0] at h
          exact h
        have hxT : x * T = T * xx hσ ⟨1, by decide⟩ s' := by
          rw [← hTx]; group
        have hxinv : x⁻¹ = xx hσ ⟨1, by decide⟩ (-1) := by
          rw [hx, inv_eq_iff_mul_eq_one, ← xx_add]
          have : (1 : Apar σ ⟨1, by decide⟩) + -1 = 0 := by ring
          rw [this, xx_zero]
        have hxL : x ∈ Levi hσ ⟨1, by decide⟩ := xx_mem_levi hσ _ _
        have hxsL : xx hσ ⟨1, by decide⟩ s' ∈ Levi hσ ⟨1, by decide⟩ := xx_mem_levi hσ _ _
        have hV1 : x * V * x⁻¹ ∈ NegRad (σ := σ) ⟨1, by decide⟩ := A.conj_negrad hσ _ hxL hn
        have hq' : xx hσ ⟨1, by decide⟩ s' * u * (xx hσ ⟨1, by decide⟩ s')⁻¹ ∈
            Rad (σ := σ) ⟨1, by decide⟩ := A.conj_rad hσ _ hxsL hq
        have hb' : s' + -1 ≠ 0 := by
          intro h0
          apply hsBne
          have : s' = 1 := by linear_combination h0
          have h1 : ((sB : K))⁻¹ = 1 := this
          have := inv_eq_one.1 h1
          exact this
        have jp1 : 1 < Tag.rank .G2 := by decide
        have hstate : x * (V * T * u) * x⁻¹ = (x * V * x⁻¹) * T *
            ((xx hσ ⟨1, by decide⟩ s' * u * (xx hσ ⟨1, by decide⟩ s')⁻¹) *
              xx hσ ⟨1, jp1⟩ (s' + -1)) := by
          have e : xx hσ ⟨1, jp1⟩ (s' + -1) =
              xx hσ ⟨1, jp1⟩ s' * xx hσ ⟨1, jp1⟩ (-1) := xx_add hσ _ _ _
          rw [e]
          calc x * (V * T * u) * x⁻¹ = (x * V * x⁻¹) * (x * T) * u * x⁻¹ := by group
            _ = (x * V * x⁻¹) * (T * xx hσ ⟨1, by decide⟩ s') * u * x⁻¹ := by rw [hxT]
            _ = _ := by rw [hxinv]; group
        refine GoodCell.of_conj hσ x hstate ?_
        exact caseB (x * V * x⁻¹) _ _ (A.negrad_le_neg _ hV1) hq' hb'
      · rw [hue]; exact caseB V q b hV hq hb
    · exact caseC V n u c hV hu hn hc hVe
  · exact resolve_alpha hσ ha hm1 hV hu

end CFSG.LeanEval.Ore.TrialityD4Core
