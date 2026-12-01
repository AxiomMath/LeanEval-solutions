module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualFullNonoscillatory
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryDyadicAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullNonoscillatoryDyadicAssembly
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- The full nonoscillatory physical range, including the genuine input-volume restriction. -/
def admissible (q T η : ℝ) (v : Index) : Prop :=
  NonoscillatoryDyadicAssembly.admissible q T η v ∧
  q/2 ≤ modulus v ∧
  NormalizedMinusEstimate.volumeScale (primal v) ≤ q^3*T^3*q^η

/-- The literal sum of both complete sampled coefficients, with external normalization. -/
def block {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (v : Index) (e : Signs) : ℂ :=
  ((∑' w : GlobalHSeries.Index, HActualMellin.sampledPlus χ T d (primal v) e
    (ActualScaledPhaseBound.cutoff (RescaledFourierProfile.physicalScales q (dual v) (modulus v))
      DyadicFourierCutoff.modulusWindow) w) +
   ∑' w : GlobalHSeries.Index, HActualMellin.sampledMinus χ T d (primal v) e
    (ActualScaledPhaseBound.cutoff (RescaledFourierProfile.physicalScales q (dual v) (modulus v))
      DyadicFourierCutoff.modulusWindow) w) / ((q:ℂ)*(modulus v:ℂ)^2)

lemma norm_block_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (v : Index) (e : Signs) : ‖block χ T d v e‖ ≤
      ActualSmallPhaseBound.mass χ T d (primal v) e (dual v) (modulus v)
        DyadicFourierCutoff.modulusWindow := by
  have hC : 0 < modulus v := pow_pos (by norm_num) _
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  simp only [block,ActualSmallPhaseBound.mass,norm_div,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

/-- Actual finite complex sums are dominated by the sum of the separate complete sampled masses. -/
theorem norm_sum_le_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d : ℝ) (S : Finset Index) :
    ‖∑ v ∈ S, ∑ e : Signs, block χ T d v e‖ ≤
      ∑ v ∈ S, ∑ e : Signs, ActualSmallPhaseBound.mass χ T d (primal v) e (dual v)
        (modulus v) DyadicFourierCutoff.modulusWindow := by
  calc
    _ ≤ ∑ v ∈ S, ‖∑ e : Signs, block χ T d v e‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun v _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun e _ => norm_block_le_mass χ T d v e)))

/-- Sum both complete sampled contributions, including their actual principal terms,
over all eight octants and every polynomially bounded dyadic scale in the complete nonoscillatory range. -/
theorem exists_sum_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    {L : ℝ} (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ S : Finset Index, (∀ v ∈ S, ∀ i, (2:ℝ)^(v i) ≤ (q:ℝ)^L) →
      (∀ v ∈ S, admissible q T η v) →
      (∑ v ∈ S, ∑ e : Signs, ActualSmallPhaseBound.mass χ T d (primal v) e (dual v)
        (modulus v) DyadicFourierCutoff.modulusWindow) ≤ K*T^32*(q:ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := ActualFullNonoscillatory.exists_modulus_bound hA hprime L hL (half_pos hε)
  obtain ⟨D,hD,hcount⟩ := DyadicScaleCount.exists_card_bound 7 hL (half_pos hε)
  refine ⟨η,8*K*D,hη,hη1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd S hscale hadm
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq1
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hpoint (v : Index) (hv : v ∈ S) (e : Signs) :
      ActualSmallPhaseBound.mass χ T d (primal v) e (dual v) (modulus v)
        DyadicFourierCutoff.modulusWindow ≤ K*T^32*(q:ℝ)^(ε/2) := by
    have ha := hadm v hv
    exact hb q hq2 hq χ hχ T d hT hTq hd (primal v) e (dual v) (modulus v)
      (fun i => pow_pos (by norm_num) _) ha.2.1 (hscale v hv 6)
      ha.1.1 ha.1.2 ha.2.2
  calc
    _ ≤ ∑ v ∈ S, ∑ _e : Signs, K*T^32*(q:ℝ)^(ε/2) := by
      apply Finset.sum_le_sum
      intro v hv
      exact Finset.sum_le_sum (fun e _ => hpoint v hv e)
    _ = (S.card:ℝ)*8*(K*T^32*(q:ℝ)^(ε/2)) := by simp [Signs]; ring
    _ ≤ (D*(q:ℝ)^(ε/2))*8*(K*T^32*(q:ℝ)^(ε/2)) := by
      gcongr
      exact hcount q hq1 S hscale
    _ = _ := by
      have he : (q:ℝ)^(ε/2)*(q:ℝ)^(ε/2) = (q:ℝ)^ε := by rw [← Real.rpow_add hq0]; congr 1; ring
      calc
        _ = (8*K*D)*T^32*((q:ℝ)^(ε/2)*(q:ℝ)^(ε/2)) := by ring
        _ = _ := by rw [he]

end DirichletWeylBound.FullNonoscillatoryDyadicAssembly
