module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentConductorAlgebra
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeOrientedTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.ConductorThresholdMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentEndpoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeOrientedEndpoint
open Complex MeasureTheory FrickeOrientedMoment FrickeOrientedTransfer

/-- Explicit remaining low-height moment producer for the literal cusp-zero density with its inverse-character sixth power.
Its conductor power is q^eta; the transfer contributes the additional factor q. -/
def LowAboveThreshold : Prop :=
  ∃ B : ℝ, 2<B ∧ ∀ η : ℝ, 0<η → ∃ Q A : ℝ, 0≤A ∧
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ≠1 → Q≤(q:ℝ) → ∀ T : ℝ, 1≤T → T≤(q:ℝ)^(1/13:ℝ) →
      (∫ t in -T..T, naturalSixth χ t)≤A*(q:ℝ)^η*T^B

/-- Explicit remaining short-interval producer, with independent loss and threshold. -/
def ShortBound : Prop :=
  ∀ η : ℝ, 0<η → ∀ δ : ℝ, 0<δ →
    ∃ A : ℝ, 0≤A ∧ ∃ K : ℝ, 1≤K ∧
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ≠1 → ∀ T : ℝ, K*(q:ℝ)^δ≤T →
        (∫ t in T..T+1, naturalSixth χ t)≤A*(q:ℝ)^η*T^(1+η)

/-- The oriented low-density premise yields the existing exact root obligation. -/
theorem low_of_oriented (h : LowAboveThreshold) : ConductorThresholdMoment.LowHeightAboveThreshold := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B+1,by linarith,?_⟩
  intro η hη
  let θ := min (η/2) 1
  have hθ : 0<θ := lt_min (by positivity) zero_lt_one
  have hθη : 2*θ≤η := by have := min_le_left (η/2) 1; dsimp [θ]; linarith
  have hθ1 : θ≤1 := min_le_right _ _
  obtain ⟨Q,A,hA,hbound⟩ := h θ hθ
  obtain ⟨C,hC,htransfer⟩ := integral_transfer θ hθ
  refine ⟨Q,C*2^θ*A,by positivity,?_⟩
  intro q hq _ χ hprim hχ hlarge T hT hlow
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT0 : 0<T := by linarith
  have hi := hbound q hq (χ⁻¹) hprim.inv (by simpa only [inv_ne_one] using hχ) hlarge T hT hlow
  calc
    _ ≤ C*(q:ℝ)*((q:ℝ)*(1+T))^θ*(∫ t in -T..T, naturalSixth (χ⁻¹) t) :=
      by simpa only [inv_inv] using
        htransfer q (χ⁻¹) (-T) T T (by linarith) hT0.le (fun _ ht => abs_le.mpr ht)
    _ ≤ C*(q:ℝ)*((q:ℝ)*(1+T))^θ*(A*(q:ℝ)^θ*T^B) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ C*(q:ℝ)*((q:ℝ)*(2*T))^θ*(A*(q:ℝ)^θ*T^B) := by
      gcongr
      linarith
    _ = (C*2^θ*A)*(q:ℝ)^(1+2*θ)*T^(B+θ) :=
      MomentConductorAlgebra.combine hq0 hT0 (by norm_num) C A θ B
    _ ≤ _ := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) (by positivity))
        (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) (by positivity) (by positivity)

/-- The oriented short-density premise yields the existing exact short moment obligation. -/
theorem short_of_oriented (h : ShortBound) : WeightedShortMomentBound := by
  intro η hη δ hδ
  have hhalf : 0<η/2 := by positivity
  obtain ⟨A,hA,K,hK,hbound⟩ := h (η/2) hhalf δ hδ
  obtain ⟨C,hC,htransfer⟩ := integral_transfer (η/2) hhalf
  refine ⟨C*3^(η/2)*A,by positivity,K,hK,?_⟩
  intro q hq _ χ hprim hχ T hT
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT1 : 1≤T := by
    have hp := Real.one_le_rpow hq1 hδ.le
    nlinarith
  have hT0 : 0<T := by linarith
  have hi := hbound q hq (χ⁻¹) hprim.inv (by simpa only [inv_ne_one] using hχ) T hT
  calc
    _ ≤ C*(q:ℝ)*((q:ℝ)*(1+(T+1)))^(η/2)*(∫ t in T..T+1, naturalSixth (χ⁻¹) t) :=
      by simpa only [inv_inv] using
        htransfer q (χ⁻¹) T (T+1) (T+1) (by linarith) (by linarith)
          (fun t ht => by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.2)
    _ ≤ C*(q:ℝ)*((q:ℝ)*(1+(T+1)))^(η/2)*(A*(q:ℝ)^(η/2)*T^(1+η/2)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ ≤ C*(q:ℝ)*((q:ℝ)*(3*T))^(η/2)*(A*(q:ℝ)^(η/2)*T^(1+η/2)) := by
      gcongr
      linarith
    _ = _ := by
      rw [MomentConductorAlgebra.combine hq0 hT0 (by norm_num) C A (η/2) (1+η/2)]
      congr 2 <;> ring

/-- Conditional benchmark consumer: actual moment producers, extraction, and zeta
remain explicit premises; no spectral or moment estimate is asserted here. -/
theorem corollary_of_oriented_inputs (hLow : LowAboveThreshold) (hShort : ShortBound)
    (hExtract : WeightedPointwiseExtraction) (hZeta : ZetaWeylBound)
    (ε : ℝ) (hε : 0<ε) : ∃ C : ℝ,
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ.IsPrimitive) (t : ℝ),
        ‖χ.LFunction (1/2+I*t)‖≤C*q^(1/6+ε)*(1+|t|)^(1/6+ε) := by
  apply corollary_1_3_of_moment_inputs hExtract _ hZeta ε hε
  exact gaussianMomentBound_of_global_and_short
    (GlobalMomentReduction.globalMomentBound_of_low_height
      (ConductorThresholdMoment.lowHeight_of_above (low_of_oriented hLow)))
    (short_of_oriented hShort)

end DirichletWeylBound.FrickeOrientedEndpoint
