module

public import LeanEval.Ore.Lie.TrialityD4.ThreeBit9

/-!
# ³D₄(3) bit route: the bit-good Levi decomposition

`d4_levi_bit`: every element of `³D₄(3)` has a conjugate `x * ρ₁(S) * y`, `x ∈ NegRad 1`,
`y ∈ Rad 1`, `S ∈ SL₂(F₂₇)`.  (No nondegeneracy of `S`: that is the separate repair step.)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem CFSG.LieType.Universal
  CFSG.LieType.SpecialLinear CFSG.ClassicalInvolution.G2D4Models

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

include hσ in
/-- **Big cell with the bit controlled.** -/
theorem d4_good (hq3 : Nat.card (fixedField σ) = 3) (hFr : ∀ c, σ c = c ^ 3)
    (hcard : Nat.card K = 27) (g : twistedGroup σ) : GoodCell hσ g := by
  obtain ⟨kk, V, hV, t, ht, u, hu, he⟩ := d4t_bigcell_all hσ g
  obtain ⟨a, w, rfl⟩ := exists_tt_decomp hσ ht
  have hgood : ∀ (V' u' : twistedGroup σ) (a' : (fixedField σ)ˣ), a' = 1 →
      V' ∈ Neg (σ := σ) → u' ∈ Pos (σ := σ) →
      GoodCell hσ (V' * (ttα hσ a' * ttβ hσ w) * u') := by
    intro V' u' a' ha' hV' hu'
    refine ⟨1, V', ttα hσ a' * ttβ hσ w, u', by rw [one_mul, inv_one, mul_one], hV', ⟨w, ?_⟩, hu'⟩
    rw [ha', ttα_one, one_mul]; rfl
  rcases units_pm_one_card3 hq3 a with ha | ha
  · exact GoodCell.of_conj hσ kk he (hgood V u a ha hV hu)
  · by_cases hne : (-1 : K) = 1
    · have : a = 1 := by
        rw [ha]
        apply Units.ext; apply Subtype.ext
        simpa using hne
      exact GoodCell.of_conj hσ kk he (hgood V u a this hV hu)
    · exact GoodCell.of_conj hσ kk he (resolve_bad hσ hq3 hFr hcard hne ha hV hu)

include hσ in
/-- **P1–P4 output.** -/
theorem d4_levi_bit (hq3 : Nat.card (fixedField σ) = 3) (hFr : ∀ c, σ c = c ^ 3)
    (hcard : Nat.card K = 27) (g : twistedGroup σ) :
    ∃ kk x y : twistedGroup σ, ∃ S : Matrix.SpecialLinearGroup (Fin 2) K,
      x ∈ NegRad (σ := σ) ⟨1, by decide⟩ ∧ y ∈ Rad (σ := σ) ⟨1, by decide⟩ ∧
      kk * g * kk⁻¹ = x * rho hσ ⟨1, by decide⟩ S * y := by
  have jp1 : 1 < Tag.rank .G2 := by decide
  obtain ⟨kk, V, t, u, he, hV, ⟨w, rfl⟩, hu⟩ := d4_good hσ hq3 hFr hcard g
  obtain ⟨c, n, hn, rfl⟩ := FieldsB.neg_decomp hσ ⟨1, by decide⟩ hV
  obtain ⟨q, hq, b, rfl⟩ := FieldsB.pos_decomp hσ ⟨1, by decide⟩ hu
  have hyL : yy hσ ⟨1, by decide⟩ c ∈ Levi hσ ⟨1, by decide⟩ := yy_mem_levi hσ _ _
  have hxL : xx hσ ⟨1, by decide⟩ b ∈ Levi hσ ⟨1, by decide⟩ := xx_mem_levi hσ _ _
  have hxL' : (xx hσ ⟨1, by decide⟩ b)⁻¹ ∈ Levi hσ ⟨1, by decide⟩ := inv_mem hxL
  refine ⟨kk, yy hσ ⟨1, by decide⟩ c * n * (yy hσ ⟨1, by decide⟩ c)⁻¹,
    (xx hσ ⟨1, by decide⟩ b)⁻¹ * q * xx hσ ⟨1, by decide⟩ b,
    (vSL c * HSL (show (Apar σ ⟨1, jp1⟩)ˣ from w) * uSL b : Matrix.SpecialLinearGroup (Fin 2) (Apar σ ⟨1, jp1⟩)),
    A.conj_negrad hσ _ hyL hn, ?_, ?_⟩
  · have := A.conj_rad hσ ⟨1, by decide⟩ hxL' hq
    simpa using this
  · rw [he]
    have e : rho hσ ⟨1, by decide⟩ (vSL c * HSL (show (Apar σ ⟨1, jp1⟩)ˣ from w) * uSL b : Matrix.SpecialLinearGroup (Fin 2) (Apar σ ⟨1, jp1⟩)) =
        yy hσ ⟨1, by decide⟩ c * tt hσ ⟨1, by decide⟩ w * xx hσ ⟨1, by decide⟩ b := by
      rw [map_mul, map_mul]; rfl
    rw [e]
    group

end CFSG.LeanEval.Ore.TrialityD4Core
