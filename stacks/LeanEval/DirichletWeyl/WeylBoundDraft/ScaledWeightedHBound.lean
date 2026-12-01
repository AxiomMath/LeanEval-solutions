module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedHBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryHParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPhaseParameters

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScaledWeightedHBound
open Complex Real MeasureTheory Set ProductMellin RescaledFourierProfile
open scoped ContDiff

/-- A complete weighted H sum with a genuine normalized Mellin bound and exact physical scales. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (r c ε : ℝ) (hr : 1/2 < r) (hc : 0 < c) (hc1 : c < 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ w : (ZMod q)ˣ,
      ∀ (C : ℝ) (M : Fin 3 → ℝ), (q:ℝ)/2 ≤ C → (∀ i, 1 ≤ M i) →
      ∀ F : Space 4 → ℂ, ContDiff ℝ ∞ F →
      Function.support F ⊆ box (fun _ => 1/2) (fun _ => 2) →
      ∀ U : ℝ, 0 ≤ U →
      (∀ σ ∈ (Icc (fun _ : Fin 4 => 1-c) (fun _ => 1) ∪ {fun _ => r}), ∀ t : Space 4,
        (1+‖t‖)^13*‖verticalSpectrum F σ t‖ ≤ U) →
      ‖∑' v : GlobalHSeries.Index, HSeriesMellin.weightedTerm χ w
        (MellinScaling.dilate (physicalScales q M C) F) v‖ ≤
        K*U*((C*(∏ i, M i)/(q:ℝ))*(q:ℝ)^(c+ε)+
          (C*(∏ i, M i)/(q:ℝ))^r*(q:ℝ)^(3/2+ε)) := by
  obtain ⟨B,hB,hb⟩ := WeightedHBound.exists_bound hA hprime r c ε hr hc hc1 hε hε1
  refine ⟨16*B,by positivity,?_⟩
  intro q _ hq χ hχ w C M hClo hM F hf hs U hU hd
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hC : 0 < C := by linarith
  have hMp : ∀ i, 0 < M i := fun i => lt_of_lt_of_le (by norm_num) (hM i)
  let V := physicalScales q M C
  let S := C*(∏ i, M i)/(q:ℝ)
  have hS : 0 < S := div_pos (mul_pos hC (Finset.prod_pos (fun i _ => hMp i))) hq0
  have hV : ∀ i, 0 < V i := physicalScales_pos hMp hC
  have hVhalf : ∀ i, 1/2 ≤ V i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (1/2:ℝ) ≤ C/(q:ℝ)
      exact (le_div_iff₀ hq0).mpr (by linarith)
    · simpa only [V,physicalScales,Fin.lastCases_castSucc] using (show (1/2:ℝ) ≤ M j by linarith [hM j])
  have hprod : (∏ i, V i) = S := PhysicalPhaseParameters.product_scales M C
  have hp : PrincipalResidueBound.MellinBound (MellinScaling.dilate V F) c (16*S*U) := by
    intro σ hσ t
    have hσE : σ ∈ Icc (fun _ : Fin 4 => 1-c) (fun _ => 1) ∪ {fun _ => r} := Or.inl ⟨fun i => (hσ i).1,fun i => (hσ i).2⟩
    have hbd : ∀ t : Space 4, (1+‖t‖)^13*‖verticalSpectrum F σ t‖ ≤ U := by
      intro t
      exact hd σ hσE t
    have hscale : (∏ i, (V i)^(σ i)) ≤ 16*S := by
      rw [← hprod]
      exact StationaryHParameters.product_bound hVhalf (fun i => by linarith [(hσ i).1]) (fun i => (hσ i).2)
    exact (MellinScaling.weighted_spectrum_bound V hV σ 13 hbd t).trans
      (mul_le_mul_of_nonneg_right hscale hU)
  have hn : ∀ t : Space 4, (1+‖t‖)^10*‖verticalSpectrum (MellinScaling.dilate V F) (fun _ => r) t‖ ≤ S^r*U := by
    have hbd : ∀ t : Space 4, (1+‖t‖)^10*‖verticalSpectrum F (fun _ => r) t‖ ≤ U := by
      intro t
      calc
        _ ≤ (1+‖t‖)^13*‖verticalSpectrum F (fun _ => r) t‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by have := norm_nonneg t; linarith) (by norm_num)) (norm_nonneg _)
        _ ≤ U := hd _ (Or.inr rfl) t
    intro t
    have hh := MellinScaling.weighted_spectrum_bound V hV (fun _ => r) 10 hbd t
    simpa only [V,S,PhysicalPhaseParameters.product_scale_powers hMp hC r] using hh
  have hsum := hb q hq χ hχ w (MellinScaling.dilate V F)
    (fun i => V i*(1/2)) (fun i => V i*2) (MellinScaling.contDiff_dilate V hf)
    (fun i => mul_pos (hV i) (by norm_num)) (MellinScaling.support_dilate V hV hs)
    (16*S*U) (S^r*U) (by positivity) (by positivity) hp (fun _ => r) (fun _ => le_rfl) hn
  calc
    _ ≤ B*((16*S*U)*(q:ℝ)^(c+ε)+(S^r*U)*(q:ℝ)^(3/2+ε)) := hsum
    _ = B*U*(16*(S*(q:ℝ)^(c+ε))+(S^r*(q:ℝ)^(3/2+ε))) := by ring
    _ ≤ B*U*(16*(S*(q:ℝ)^(c+ε))+16*(S^r*(q:ℝ)^(3/2+ε))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB.le hU)
      apply add_le_add_right
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = _ := by dsimp [S]; ring

end DirichletWeylBound.ScaledWeightedHBound
