module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFullPrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeightFrequencyResidual
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSmallPhaseBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeightFrequencyFull
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile ActualPrincipalNonoscillatory
open ActualSmallPhaseBound (mass norm_div_le)
open scoped ContDiff

/-- Both complete sampled sums throughout the nonoscillatory physical range.
The actual principal terms and all residues are included; only the nonprincipal
part uses the explicit prime-field input. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ η K : ℝ, 7 ≤ N ∧ 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → (∀ i,M i≤(q:ℝ)^L) → (q:ℝ)/2 ≤ C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ 16*T^2*(q:ℝ)^η) →
      NormalizedMinusEstimate.volumeScale k ≤ (q:ℝ)^3*T^3*(q:ℝ)^η →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ N, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      mass χ T d k e M C Ψ ≤ K*J*T^38*(q:ℝ)^ε := by
  obtain ⟨ηp,Kp,hηp,hηp1,hKp,hp⟩ := HeightFrequencyResidual.exists_plus_bound hA hprime L hL hε
  obtain ⟨ηm,Km,hηm,hηm1,hKm,hm⟩ := HeightFrequencyResidual.exists_minus_bound hA hprime L hL hε
  obtain ⟨N,η₀,K₀,hN,hη₀,hη₀1,hK₀,h₀⟩ := HeightFullPrincipal.exists_bound L hL hε
  let η := min (min ηp ηm) η₀
  refine ⟨N,η,Kp+Km+2*K₀,hN,lt_min (lt_min hηp hηm) hη₀,
    (min_le_right _ _).trans hη₀1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hMQ hClo hCQ hX hμ hV Ψ hΨ hs J hJ hΨJ
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hq2r : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hC : 0 < C := by linarith
  have he {η' : ℝ} (hle : η ≤ η') : (q:ℝ)^η ≤ (q:ℝ)^η' :=
    Real.rpow_le_rpow_of_exponent_le hq1 hle
  have hlep : η ≤ ηp := (min_le_left _ _).trans (min_le_left _ _)
  have hlem : η ≤ ηm := (min_le_left _ _).trans (min_le_right _ _)
  have hle₀ : η ≤ η₀ := min_le_right _ _
  have hp' := hp q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hMQ
    (hX.trans (mul_le_mul_of_nonneg_left (he hlep) (sq_nonneg T)))
    (fun i => (hμ i).trans (mul_le_mul_of_nonneg_left (he hlep) (by positivity))) Ψ hΨ hs J hJ
    (fun j hj z hz => hΨJ j (hj.trans hN) z hz)
  have hm' := hm q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hMQ
    (hX.trans (mul_le_mul_of_nonneg_left (he hlem) (sq_nonneg T)))
    (fun i => (hμ i).trans (mul_le_mul_of_nonneg_left (he hlem) (by positivity))) Ψ hΨ hs J hJ
    (fun j hj z hz => hΨJ j (hj.trans hN) z hz)
  have h₀' := h₀ q hq2 hq χ hχ T d hT hTq hd k e M C hM hMQ hClo hCQ
    (hX.trans (mul_le_mul_of_nonneg_left (he hle₀) (sq_nonneg T)))
    (fun i => (hμ i).trans (mul_le_mul_of_nonneg_left (he hle₀) (by positivity)))
    (hV.trans (mul_le_mul_of_nonneg_left (he hle₀) (by positivity))) Ψ hΨ hs J hJ
    hΨJ
  have hden : 0 ≤ (q:ℝ)*C^2 := by positivity
  have hbP := norm_div_le hden hp' h₀'.1
  have hbM := norm_div_le hden hm' h₀'.2
  have h17 : T^29 ≤ T^38 := pow_le_pow_right₀ hT (by norm_num)
  have h32 : T^32≤T^38 := pow_le_pow_right₀ hT (by norm_num)
  calc
    _ ≤ (Kp*J*T^29*(q:ℝ)^ε+K₀*J*T^32*(q:ℝ)^ε)+
      (Km*J*T^38*(q:ℝ)^ε+K₀*J*T^32*(q:ℝ)^ε) := by
        unfold mass
        rw [add_div]
        exact add_le_add hbP hbM
    _ ≤ (Kp*J*T^38*(q:ℝ)^ε+K₀*J*T^38*(q:ℝ)^ε)+
      (Km*J*T^38*(q:ℝ)^ε+K₀*J*T^38*(q:ℝ)^ε) := by gcongr
    _ = _ := by ring

/-- The actual inverse-square modulus window has all required spatial jets,
including the parameter-dependent residue integration-by-parts order. -/
theorem exists_modulus_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → (∀ i,M i≤(q:ℝ)^L) → (q:ℝ)/2 ≤ C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ 16*T^2*(q:ℝ)^η) →
      NormalizedMinusEstimate.volumeScale k ≤ (q:ℝ)^3*T^3*(q:ℝ)^η →
      mass χ T d k e M C DyadicFourierCutoff.modulusWindow ≤ K*T^38*(q:ℝ)^ε := by
  obtain ⟨N,η,K,hN,hη,hη1,hK,hb⟩ := exists_bound hA hprime L hL hε
  obtain ⟨J,hJ,hjets⟩ := DyadicFourierCutoff.exists_modulus_jet_bound N
  refine ⟨η,K*J,hη,hη1,mul_pos hK hJ,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hMQ hClo hCQ hX hμ hV
  exact hb q hq2 hq χ hχ T d hT hTq hd k e M C hM hMQ hClo hCQ hX hμ hV
    DyadicFourierCutoff.modulusWindow DyadicFourierCutoff.contDiff_modulusWindow
    DyadicFourierCutoff.support_modulusWindow J hJ.le hjets

end DirichletWeylBound.HeightFrequencyFull
