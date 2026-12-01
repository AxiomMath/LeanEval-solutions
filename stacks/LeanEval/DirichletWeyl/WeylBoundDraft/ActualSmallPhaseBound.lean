module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPrincipalNonoscillatoryLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualNonoscillatoryLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusNonoscillatoryLoss
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSmallPhaseBound
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile ActualPrincipalNonoscillatory
open scoped ContDiff

/-- Literal sampled sums, with their principal contributions included. -/
def mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) (Ψ : FourSpace → ℝ) : ℝ :=
  (‖∑' v : GlobalHSeries.Index, HActualMellin.sampledPlus χ T d k e
    (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ) v‖ +
   ‖∑' v : GlobalHSeries.Index, HActualMellin.sampledMinus χ T d k e
    (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ) v‖) / ((q:ℝ)*C^2)

theorem norm_div_le {z p : ℂ} {D R P : ℝ} (hD : 0 ≤ D)
    (hr : ‖z-p‖/D ≤ R) (hp : ‖p‖/D ≤ P) : ‖z‖/D ≤ R+P := by
  calc
    _ ≤ (‖z-p‖+‖p‖)/D := div_le_div_of_nonneg_right (by simpa using norm_add_le (z-p) p) hD
    _ ≤ _ := by rw [add_div]; exact add_le_add hr hp

/-- A complete small-phase sampled block, retaining its actual principal term. -/
theorem exists_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ (q:ℝ)^η) →
      (∏ i, M i)/C ≤ (q:ℝ)^η →
      NormalizedMinusEstimate.volumeScale k ≤ (q:ℝ)^3*T^3*(q:ℝ)^η →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 7, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      mass χ T d k e M C Ψ ≤ K*J*T^26*(q:ℝ)^ε := by
  obtain ⟨ηp,Kp,hηp,hηp1,hKp,hp⟩ := ActualNonoscillatoryLoss.exists_bound hA hprime L hL hε
  obtain ⟨ηm,Km,hηm,hηm1,hKm,hm⟩ := ActualMinusNonoscillatoryLoss.exists_bound hA hprime L hL hε
  obtain ⟨η₀,K₀,hη₀,hη₀1,hK₀,h₀⟩ := ActualPrincipalNonoscillatoryLoss.exists_bound L hL hε
  let η := min (min ηp ηm) η₀
  refine ⟨η,Kp+Km+2*K₀,lt_min (lt_min hηp hηm) hη₀,
    (min_le_right _ _).trans hη₀1,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ hP hV Ψ hΨ hs J hJ hΨJ
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have he {η' : ℝ} (hle : η ≤ η') : (q:ℝ)^η ≤ (q:ℝ)^η' :=
    Real.rpow_le_rpow_of_exponent_le hq1 hle
  have hlep : η ≤ ηp := (min_le_left _ _).trans (min_le_left _ _)
  have hlem : η ≤ ηm := (min_le_left _ _).trans (min_le_right _ _)
  have hle₀ : η ≤ η₀ := min_le_right _ _
  have hp' := hp q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ
    (hX.trans (mul_le_mul_of_nonneg_left (he hlep) (sq_nonneg T)))
    (fun i => (hμ i).trans (he hlep)) Ψ hΨ hs J hJ hΨJ
  have hm' := hm q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ
    (hX.trans (mul_le_mul_of_nonneg_left (he hlem) (sq_nonneg T)))
    (fun i => (hμ i).trans (he hlem)) Ψ hΨ hs J hJ hΨJ
  have h₀' := h₀ q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ
    (hX.trans (mul_le_mul_of_nonneg_left (he hle₀) (sq_nonneg T)))
    (fun i => (hμ i).trans (he hle₀)) (hP.trans (he hle₀))
    (hV.trans (mul_le_mul_of_nonneg_left (he hle₀) (by positivity))) Ψ hΨ hs J hJ
    (fun j hj z hz => hΨJ j (by omega) z hz)
  have hden : 0 ≤ (q:ℝ)*C^2 := by positivity
  have hbP := norm_div_le hden hp' h₀'.1
  have hbM := norm_div_le hden hm' h₀'.2
  have h17 : T^17 ≤ T^26 := pow_le_pow_right₀ hT (by norm_num)
  have h20 : T^20 ≤ T^26 := pow_le_pow_right₀ hT (by norm_num)
  calc
    _ ≤ (Kp*J*T^17*(q:ℝ)^ε+K₀*J*T^20*(q:ℝ)^ε)+
      (Km*J*T^26*(q:ℝ)^ε+K₀*J*T^20*(q:ℝ)^ε) := by
        unfold mass
        rw [add_div]
        exact add_le_add hbP hbM
    _ ≤ (Kp*J*T^26*(q:ℝ)^ε+K₀*J*T^26*(q:ℝ)^ε)+
      (Km*J*T^26*(q:ℝ)^ε+K₀*J*T^26*(q:ℝ)^ε) := by gcongr
    _ = _ := by ring

/-- The genuine inverse-square dyadic window supplies all seven required jets. -/
theorem exists_modulus_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (L : ℝ) (hL : 0 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < K ∧
      ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → T ≤ q → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → C ≤ (q:ℝ)^L →
      NormalizedMinusEstimate.argumentScale k C ≤ T^2*(q:ℝ)^η →
      (∀ i, frequencyScale k M C i ≤ (q:ℝ)^η) →
      (∏ i, M i)/C ≤ (q:ℝ)^η →
      NormalizedMinusEstimate.volumeScale k ≤ (q:ℝ)^3*T^3*(q:ℝ)^η →
      mass χ T d k e M C DyadicFourierCutoff.modulusWindow ≤ K*T^26*(q:ℝ)^ε := by
  obtain ⟨η,K,hη,hη1,hK,hb⟩ := exists_bound hA hprime L hL hε
  obtain ⟨J,hJ,hjets⟩ := DyadicFourierCutoff.exists_modulus_jet_bound 7
  refine ⟨η,K*J,hη,hη1,mul_pos hK hJ,?_⟩
  intro q _ hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ hP hV
  exact hb q hq2 hq χ hχ T d hT hTq hd k e M C hM hC hCQ hX hμ hP hV
    DyadicFourierCutoff.modulusWindow DyadicFourierCutoff.contDiff_modulusWindow
    DyadicFourierCutoff.support_modulusWindow J hJ.le hjets

end DirichletWeylBound.ActualSmallPhaseBound
