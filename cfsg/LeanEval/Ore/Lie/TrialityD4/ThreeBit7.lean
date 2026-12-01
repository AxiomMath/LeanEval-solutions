module

public import LeanEval.Ore.Lie.TrialityD4.ThreeBit6

/-!
# ³D₄(3) bit route, P4b: a bad state whose torus part acts by `-1` on the long root group
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem CFSG.LieType.Universal
  CFSG.LieType.SpecialLinear CFSG.ClassicalInvolution.G2D4Models

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- rank-one tori of the long / short relative node -/
@[expose] def ttα (hσ : ∀ c, σ (σ (σ c)) = c) (a : (fixedField σ)ˣ) : twistedGroup σ :=
  tt hσ ⟨0, by decide⟩ a

@[expose] def ttβ (hσ : ∀ c, σ (σ (σ c)) = c) (w : Kˣ) : twistedGroup σ :=
  tt hσ ⟨1, by decide⟩ w

theorem ttα_mul (a b : (fixedField σ)ˣ) : ttα hσ a * ttα hσ b = ttα hσ (a * b) :=
  (tt_mul hσ ⟨0, by decide⟩ a b).symm

theorem ttα_one : ttα hσ (1 : (fixedField σ)ˣ) = 1 := tt_one hσ ⟨0, by decide⟩

theorem ttβ_mul (a b : Kˣ) : ttβ hσ a * ttβ hσ b = ttβ hσ (a * b) :=
  (tt_mul hσ ⟨1, by decide⟩ a b).symm

theorem ttα_mem_tor (a : (fixedField σ)ˣ) : ttα hσ a ∈ Tor hσ := tt_mem_tor hσ ⟨0, by decide⟩ a

theorem ttβ_mem_tor (w : Kˣ) : ttβ hσ w ∈ Tor hσ := tt_mem_tor hσ ⟨1, by decide⟩ w

theorem ttα_ttβ_mem (a : (fixedField σ)ˣ) (w : Kˣ) :
    ttα hσ a * ttβ hσ w ∈ ⨆ i, hHat σ i :=
  mul_mem (Subgroup.mem_iSup_of_mem _ (A.tt_mem_hHat hσ ⟨0, by decide⟩ a))
    (Subgroup.mem_iSup_of_mem _ (A.tt_mem_hHat hσ ⟨1, by decide⟩ w))

theorem ttβ_comm_ttα (a : (fixedField σ)ˣ) (w : Kˣ) :
    ttβ hσ w * ttα hσ a = ttα hσ a * ttβ hσ w :=
  FieldsB.tor_comm hσ (ttβ_mem_tor hσ w) (ttα_mem_tor hσ a)

include hσ in
theorem resolve_alpha {V u : twistedGroup σ} {a : (fixedField σ)ˣ} {w : Kˣ} (ha : a = -1)
    (hSα : Sα σ a w = -1) (hV : V ∈ Neg (σ := σ)) (hu : u ∈ Pos (σ := σ)) :
    GoodCell hσ (V * (ttα hσ a * ttβ hσ w) * u) := by
  have hT := ttα_ttβ_mem hσ a w
  have hneg1 : ttα hσ (-1) * (ttα hσ a * ttβ hσ w) = ttβ hσ w := by
    rw [← mul_assoc, ttα_mul, ha, show (-1 : (fixedField σ)ˣ) * -1 = 1 by simp, ttα_one, one_mul]
  have hneg2 : ttα hσ a * ttβ hσ w * ttα hσ (-1) = ttβ hσ w := by
    rw [mul_assoc, ttβ_comm_ttα hσ (-1) w, ← mul_assoc, ttα_mul, ha,
      show (-1 : (fixedField σ)ˣ) * -1 = 1 by simp, ttα_one, one_mul]
  obtain ⟨c, n, hn, hVe⟩ := FieldsB.neg_decomp hσ ⟨0, by decide⟩ hV
  by_cases hc : c = 0
  · subst hc
    rw [yy_zero, one_mul] at hVe
    subst hVe
    obtain ⟨q, hq, b, hue⟩ := FieldsB.pos_decomp hσ ⟨0, by decide⟩ hu
    by_cases hb : b = 0
    · subst hb
      rw [xx_zero, mul_one] at hue
      subst hue
      obtain ⟨⟨s, hs, hC⟩, -⟩ := tt_scalars hσ a w
      have hs1 : s = -1 := by
        apply Units.ext
        apply Subtype.ext
        have : (((-1 : (fixedField σ)ˣ) : fixedField σ) : K) = -1 := by simp
        rw [this, ← hSα]; exact hs
      have hnT := weyl_conj_long hσ hC
      have hmem : slLong σ hσ (wSL (fixedField σ)) ∈ Levi hσ ⟨0, by decide⟩ :=
        Subgroup.mem_sup_left ⟨_, rfl⟩
      refine ⟨slLong σ hσ (wSL (fixedField σ)),
        slLong σ hσ (wSL (fixedField σ)) * V * (slLong σ hσ (wSL (fixedField σ)))⁻¹,
        slLong σ hσ (wSL (fixedField σ)) * (ttα hσ a * ttβ hσ w) *
          (slLong σ hσ (wSL (fixedField σ)))⁻¹,
        slLong σ hσ (wSL (fixedField σ)) * u * (slLong σ hσ (wSL (fixedField σ)))⁻¹,
        by group, A.negrad_le_neg _ (A.conj_negrad hσ _ hmem hn), ⟨w, ?_⟩,
        A.rad_le_pos _ (A.conj_rad hσ _ hmem hq)⟩
      have e : (ttα hσ a * ttβ hσ w) = tt hσ ⟨0, by decide⟩ a * tt hσ ⟨1, by decide⟩ w := rfl
      have hinv : s⁻¹ = -1 := by rw [hs1]; simp
      rw [e, hnT]
      change ttα hσ s⁻¹ * (ttα hσ a * ttβ hσ w) = ttβ hσ w
      rw [hinv]
      exact hneg1
    · obtain ⟨s, V', hV', u', hu', hfl⟩ := flip_pos_to hσ ⟨0, by decide⟩ hV hT hq hb hue (-1)
      refine GoodCell.of_conj hσ (yy hσ ⟨0, by decide⟩ s) hfl
        ⟨1, V', ttα hσ a * ttβ hσ w * ttα hσ (-1), u', by rw [one_mul, inv_one, mul_one]; rfl, hV', ⟨w, ?_⟩, hu'⟩
      exact hneg2
  · obtain ⟨s, V', hV', u', hu', hfl⟩ := flip_neg_to hσ ⟨0, by decide⟩ hV hT hu hc hn hVe (-1)
    exact GoodCell.of_conj hσ (xx hσ ⟨0, by decide⟩ s) hfl
      ⟨1, V', ttα hσ (-1) * (ttα hσ a * ttβ hσ w), u', by rw [one_mul, inv_one, mul_one]; rfl, hV', ⟨w, hneg1⟩, hu'⟩

end CFSG.LeanEval.Ore.TrialityD4Core
