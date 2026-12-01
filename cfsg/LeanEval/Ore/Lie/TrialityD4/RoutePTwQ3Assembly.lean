module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Levi
public import LeanEval.Ore.Lie.TrialityD4.FieldsA
public import LeanEval.Ore.Lie.ExcSmall.ParabolicEG

/-!
# ³D₄(3) route P: assembly in `twistedGroup σ` (`q3_mem_commutatorSet`)

Given the Gauss step at `q = 3` (`k g k⁻¹ = x ρ₁(S) y` with `S ≠ -1`, `S = 1 ∨ tr S ≠ 2`, or `g`
already a commutator) and the `H`-cover of such `S` (`HCoverHyp`): `ρ₁(S) = c (n c⁻¹ n⁻¹)` with
`c = cM (gM)` fixed-point-free on `Rad ⟨1⟩`, `NegRad ⟨1⟩` (`q3_fpf`), `n ∈ Levi ⟨1⟩`
(`levi_comm`), and `mem_commutatorSet_of_parabolic` concludes.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedD4

/-- the `H`-cover statement (proved in `HCover/Final.lean` as `h_cover`) -/
@[expose] def HCoverHyp {K : Type} [Field K] (σ : K →+* K) : Prop :=
  ∀ S : Matrix.SpecialLinearGroup (Fin 2) K, S ≠ -1 →
    (S = 1 ∨ (S : Matrix (Fin 2) (Fin 2) K) 0 0 + (S : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 2) →
    ∃ M N : Matrix (Fin 2) (Fin 2) K, M.det = -1 ∧ (N.det = 1 ∨ N.det = -1) ∧ Q3FpfM σ M ∧
      (S : Matrix (Fin 2) (Fin 2) K) = M * (N * M⁻¹ * N⁻¹)

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- **Route P at `q = 3`, pointwise.** -/
theorem q3_mem_commutatorSet (hneg : ¬ IsSquare (-1 : K)) (h2 : (2 : K) ≠ 0)
    (hcov : HCoverHyp σ) (g : twistedGroup σ)
    (hgauss : (∃ kk x ℓ y : twistedGroup σ, ∃ S : Matrix.SpecialLinearGroup (Fin 2) K,
      x ∈ NegRad (σ := σ) ⟨1, by decide⟩ ∧ y ∈ Rad (σ := σ) ⟨1, by decide⟩ ∧
      ℓ = rho hσ ⟨1, by decide⟩ S ∧ S ≠ -1 ∧
      (S = 1 ∨ (S : Matrix (Fin 2) (Fin 2) K) 0 0 + (S : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 2) ∧
      kk * g * kk⁻¹ = x * ℓ * y) ∨ g ∈ commutatorSet (twistedGroup σ)) :
    g ∈ commutatorSet (twistedGroup σ) := by
  rcases hgauss with ⟨kk, x, ℓ, y, S, hx, hy, hℓ, hS1, hS2, he⟩ | hc
  swap; · exact hc
  obtain ⟨M, N, hM, hN, hF, hSM⟩ := hcov S hS1 hS2
  obtain ⟨n, hn, hcd⟩ := levi_comm hσ hM hN hSM
  have hfpf := q3_fpf hσ hneg h2 hM hF (A := gSL M hM) rfl
  set c := cM hσ (gSL M hM)
  obtain ⟨⟨FR, hFR⟩, ⟨FN, hFN⟩⟩ := radFilt_tw hσ ⟨1, by decide⟩
  have hcL : c ∈ Levi hσ ⟨1, by decide⟩ := mul_mem (tor_le_levi hσ _ (tt_mem_tor hσ _ _))
    ((le_sup_left : (rho hσ ⟨1, by decide⟩).range ≤ Levi hσ ⟨1, by decide⟩) ⟨_, rfl⟩)
  have hLQ : ∀ u ∈ Levi hσ ⟨1, by decide⟩,
      u ∈ Subgroup.normalizer (Rad (σ := σ) ⟨1, by decide⟩ : Set (twistedGroup σ)) := by
    intro u hu
    have := FR.norm 1 le_rfl hu
    rwa [FR.first] at this
  have hLQm : ∀ u ∈ Levi hσ ⟨1, by decide⟩,
      u ∈ Subgroup.normalizer (NegRad (σ := σ) ⟨1, by decide⟩ : Set (twistedGroup σ)) := by
    intro u hu
    have := FN.norm 1 le_rfl hu
    rwa [FN.first] at this
  set d := n * c⁻¹ * n⁻¹ with hd
  have hdQ : ∀ y ∈ Rad (σ := σ) ⟨1, by decide⟩, d * y = y * d → y = 1 := by
    intro y hy hyd
    have hy' : n⁻¹ * y * n ∈ Rad (σ := σ) ⟨1, by decide⟩ := by
      have := A.conj_rad hσ ⟨1, by decide⟩ (inv_mem hn) hy
      simpa using this
    have h1 : c * (n⁻¹ * y * n) = (n⁻¹ * y * n) * c := by
      have h2 : c⁻¹ * (n⁻¹ * y * n) = (n⁻¹ * y * n) * c⁻¹ := by
        have := congrArg (fun x => n⁻¹ * x * n) hyd
        simp only [hd] at this
        simpa [mul_assoc] using this
      have := congrArg (fun x => c * x * c) h2
      simpa [mul_assoc] using this.symm
    have h3 := hfpf.1 _ hy' h1
    have : y = n * (n⁻¹ * y * n) * n⁻¹ := by group
    rw [this, h3]; group
  haveI : Finite (twistedGroup σ) := inferInstance
  refine mem_commutatorSet_of_parabolic (Rad (σ := σ) ⟨1, by decide⟩)
    (NegRad (σ := σ) ⟨1, by decide⟩) g
    ⟨kk, x, c, d, n, y, hx, hy, ?_, rfl, hLQm c hcL, hLQ d ?_, hfpf.2, hdQ⟩
  · rw [he, hℓ]
    exact congrArg (fun t => x * t * y) hcd.symm
  · exact mul_mem (mul_mem hn (inv_mem hcL)) (inv_mem hn)

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
