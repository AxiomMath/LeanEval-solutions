module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralPhysicalSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryPhysicalSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LargePhaseBands
open Real Set
open NonoscillatoryDyadicAssembly (Index primal dual modulus)

/-- Actual modulus windows change the dyadic Bessel scale by at most a factor of two. -/
theorem argument_comparison {q : ℕ} [NeZero q] (n : DyadicSeries.Scale)
    {M : Fin 3 → ℝ} {C : ℝ} (hM : ∀ i, 0<M i) (hC : 0<C)
    {w : GlobalHSeries.Index} (hw : w∈StationaryRemainderRange.band q M C) :
    NormalizedMinusEstimate.argumentScale n C/2≤
      NormalizedMinusEstimate.argumentScale n (StationaryRemainderRange.modulus q w) ∧
    NormalizedMinusEstimate.argumentScale n (StationaryRemainderRange.modulus q w)≤
      2*NormalizedMinusEstimate.argumentScale n C := by
  have hm := StationaryRemainderRange.band_modulus hM hC hw
  have hc := StationaryRemainderRange.modulus_pos q w
  have hH := Real.sqrt_nonneg (NormalizedMinusEstimate.volumeScale n)
  constructor
  · have h := div_le_div_of_nonneg_left hH hc hm.2
    exact (show NormalizedMinusEstimate.argumentScale n C/2=
      Real.sqrt (NormalizedMinusEstimate.volumeScale n)/(2*C) by unfold NormalizedMinusEstimate.argumentScale;ring).trans_le h
  · have h := div_le_div_of_nonneg_left hH (by positivity : 0<C/2) hm.1
    exact h.trans_eq (by unfold NormalizedMinusEstimate.argumentScale;ring)

/-- A center-scale condition supplies the actual spectral error hypothesis on the entire band. -/
theorem spectral_of_center {q : ℕ} [NeZero q] {T κ : ℝ} (v : Index)
    (hX : 2*T^2*(q:ℝ)^κ≤NormalizedMinusEstimate.argumentScale (primal v) (modulus v)) :
    SpectralPhysicalSum.largeOscillation q T κ v := by
  intro w hw
  have h := (argument_comparison (primal v) (fun i => pow_pos (by norm_num) _) (pow_pos (by norm_num) _) hw).1
  change NormalizedMinusEstimate.argumentScale (primal v) (modulus v)/2 ≤ _ at h
  linarith

/-- The same large spectral range supplies the true spatial remainder/offstationary hypothesis. -/
theorem spatial_of_spectral {q : ℕ} [NeZero q] {T κ : ℝ} (v : Index) (hT : 1≤T)
    (hX : SpectralPhysicalSum.largeOscillation q T κ v) :
    OffstationaryPhysicalSum.largeOscillation q κ v := by
  intro w hw
  exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT)).trans (hX w hw)

/-- The factor two in a physical window is absorbed before choosing conductor and height. -/
theorem exists_regime_threshold {η : ℝ} (hη : 0<η) :
    ∃ κ Q₀ : ℝ, 0<κ ∧ 1≤Q₀ ∧ ∀ Q T X : ℝ, Q₀≤Q → 0≤T →
      X≤T^2*Q^η ∨ 2*T^2*Q^κ≤X := by
  let κ : ℝ := η/2
  have hκ : 0<κ := half_pos hη
  let Q₀ : ℝ := (2:ℝ)^(1/κ)
  have hQ₀ : 1≤Q₀ := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨κ,Q₀,hκ,hQ₀,?_⟩
  intro Q T X hQ _hT
  have hQ1 : 1≤Q := hQ₀.trans hQ
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ1
  have hpow : 2≤Q^κ := by
    have hh := Real.rpow_le_rpow (by positivity : 0≤Q₀) hQ hκ.le
    have he : Q₀^κ=2 := by
      dsimp [Q₀]
      rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      field_simp
      norm_num
    rwa [he] at hh
  by_cases hx : X≤T^2*Q^η
  · exact Or.inl hx
  · right
    have he : Q^η=Q^κ*Q^κ := by rw [← Real.rpow_add hQ0];congr 1;dsimp [κ];ring
    apply le_trans ?_ (le_of_lt (lt_of_not_ge hx))
    rw [he]
    have hp := mul_le_mul_of_nonneg_left hpow (sq_nonneg T)
    have hp' := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hQ0.le κ)
    nlinarith

end DirichletWeylBound.LargePhaseBands
