module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCompleteSumBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyLatticeTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyCutoffPowers

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortUniformTail
open Complex MeasureTheory CoupledPoissonWeight OffstationaryLattice
open AdmissibleShortDyadicPoisson FrequencyLatticeTail

/-- A uniform squared summable majorant for every original short Fourier term. -/
lemma exists_term_bound (L : ℝ) (hL : 0 ≤ L) : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
    ∀ (q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T Δ d : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 1 ≤ Δ → Δ^2 ≤ T → 0 < d →
      ((q*r : ℕ) : ℝ) ≤ ((q:ℝ)*T)^L → (∀ i, DyadicPoisson.scales n i ≤ ((q:ℝ)*T)^L) →
      ∀ (b : Bool) (m : Fin 3 → ℤ), ‖term (r := r) χ T Δ d n b m‖ ≤ C*((q:ℝ)*T)^A*(weight m)^2 := by
  obtain ⟨C,A,hC,hA,hb⟩ := AdmissibleShortUniformLattice.exists_lattice_bound L hL
  refine ⟨C,A,hC,hA,?_⟩
  intro q r _ _ χ T Δ d n hT hΔ hDT hd hc hn b m
  have hc1 : (1:ℝ) ≤ (q*r : ℕ) := by exact_mod_cast (NeZero.one_le : 1 ≤ q*r)
  exact (AdmissibleShortCompleteSumBound.norm_term_le χ T Δ d n b m).trans
    (hb q χ T Δ d _ n hT hΔ hDT hd hc1 hc hn b m)

/-- Arbitrary conductor-height saving outside a common polynomial frequency cube.
The theorem includes Q=1, all d>0, both original signs and every character. -/
theorem exists_tail_bound (L B : ℝ) (hL : 0 ≤ L) (_hB : 0 < B) : ∃ M : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (q r : ℕ) [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T Δ d : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 1 ≤ Δ → Δ^2 ≤ T → 0 < d →
      ((q*r : ℕ) : ℝ) ≤ ((q:ℝ)*T)^L → (∀ i, DyadicPoisson.scales n i ≤ ((q:ℝ)*T)^L) →
      ∀ b : Bool, (∑' m : Fin 3 → ℤ, ‖tail (((q:ℝ)*T)^(M:ℝ)) (term (r := r) χ T Δ d n b) m‖) ≤
        C*((q:ℝ)*T)^(-B) := by
  obtain ⟨C,A,hC,hA,hb⟩ := exists_term_bound L hL
  obtain ⟨M,hM⟩ := FrequencyCutoffPowers.exists_order A B
  let S : ℝ := ∑' m : Fin 3 → ℤ, weight m
  have hS : 0 ≤ S := tsum_nonneg (fun m => (weight_pos m).le)
  refine ⟨M,C*(S+1),by positivity,?_⟩
  intro q r _ _ χ T Δ d n hT hΔ hDT hd hc hn b
  have hQ := ShortUniformScales.qT_one (q := q) hT
  have hQ0 := zero_lt_one.trans_le hQ
  have ht := sum_norm_tail_le (f := term (r := r) χ T Δ d n b)
    (by positivity : 0 ≤ C*((q:ℝ)*T)^A) (Real.rpow_pos_of_pos hQ0 (M:ℝ))
    (hb q r χ T Δ d n hT hΔ hDT hd hc hn b)
  calc
    _ ≤ (C*((q:ℝ)*T)^A)*(((q:ℝ)*T)^(M:ℝ))⁻¹^2*S := ht
    _ = C*S*(((q:ℝ)*T)^A*(((q:ℝ)*T)^(M:ℝ))⁻¹^2) := by ring
    _ ≤ C*S*((q:ℝ)*T)^(-B) := mul_le_mul_of_nonneg_left (FrequencyCutoffPowers.saving hQ hM) (by positivity)
    _ ≤ _ := by gcongr; linarith

end DirichletWeylBound.AdmissibleShortUniformTail
