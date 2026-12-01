module

public import LeanEval.Ore.Lie.TrialityD4.ThreeBit4

/-!
# ³D₄(3) bit route, P3/P4: flips to a prescribed torus value, `GoodCell`, the Weyl step
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem CFSG.LieType.Universal
  CFSG.LieType.SpecialLinear

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- `x` has a big-cell conjugate whose torus part lies in the short-root torus (so in `G1`) -/
@[expose] def GoodCell (hσ : ∀ c, σ (σ (σ c)) = c) (x : twistedGroup σ) : Prop :=
  ∃ kk V t u : twistedGroup σ, kk * x * kk⁻¹ = V * t * u ∧ V ∈ Neg (σ := σ) ∧
    (∃ w : Kˣ, t = tt hσ ⟨1, by decide⟩ w) ∧ u ∈ Pos (σ := σ)

theorem GoodCell.of_conj {x y : twistedGroup σ} (m : twistedGroup σ) (h : m * x * m⁻¹ = y)
    (hy : GoodCell hσ y) : GoodCell hσ x := by
  obtain ⟨kk, V, t, u, he, hV, ht, hu⟩ := hy
  refine ⟨kk * m, V, t, u, ?_, hV, ht, hu⟩
  rw [← he, ← h]; group

/-- flip along the `X_{-α_j}`-coordinate to a prescribed torus value -/
theorem flip_neg_to (j) {V t u : twistedGroup σ} (hV : V ∈ Neg (σ := σ))
    (ht : t ∈ ⨆ i, hHat σ i) (hu : u ∈ Pos (σ := σ)) {c : Apar σ j} (hc : c ≠ 0)
    {n : twistedGroup σ} (hn : n ∈ NegRad (σ := σ) j) (hVe : V = yy hσ j c * n)
    (l : (Apar σ j)ˣ) :
    ∃ s : Apar σ j, ∃ V' ∈ Neg (σ := σ), ∃ u' ∈ Pos (σ := σ),
      xx hσ j s * (V * t * u) * (xx hσ j s)⁻¹ = V' * (tt hσ j l * t) * u' := by
  have hval : 1 + ((l : Apar σ j) - 1) / c * c = l := by field_simp; ring
  have hs : 1 + ((l : Apar σ j) - 1) / c * c ≠ 0 := by rw [hval]; exact l.ne_zero
  obtain ⟨V', hV', u', hu', hfl⟩ := flip_neg hσ j hV ht hu hn hVe (((l : Apar σ j) - 1) / c) hs
  have hl : Units.mk0 _ hs = l := Units.ext hval
  rw [hl] at hfl
  exact ⟨_, V', hV', u', hu', hfl⟩

/-- flip along the `X_{α_j}`-coordinate to a prescribed torus value -/
theorem flip_pos_to (j) {V t u : twistedGroup σ} (hV : V ∈ Neg (σ := σ))
    (ht : t ∈ ⨆ i, hHat σ i) {q : twistedGroup σ} (hq : q ∈ Rad (σ := σ) j) {b : Apar σ j}
    (hb : b ≠ 0) (hue : u = q * xx hσ j b) (l : (Apar σ j)ˣ) :
    ∃ s : Apar σ j, ∃ V' ∈ Neg (σ := σ), ∃ u' ∈ Pos (σ := σ),
      yy hσ j s * (V * t * u) * (yy hσ j s)⁻¹ = V' * (t * tt hσ j l) * u' := by
  have hval : 1 + b * (-((1 - (l : Apar σ j)) / b)) = l := by field_simp; ring
  have hs : 1 + b * (-((1 - (l : Apar σ j)) / b)) ≠ 0 := by rw [hval]; exact l.ne_zero
  obtain ⟨V', hV', u', hu', hfl⟩ := flip_pos hσ j hV ht hq hue ((1 - (l : Apar σ j)) / b) hs
  have hl : Units.mk0 _ hs = l := Units.ext hval
  rw [hl] at hfl
  exact ⟨_, V', hV', u', hu', hfl⟩

end CFSG.LeanEval.Ore.TrialityD4Core
