module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralSpatialOffstationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSpectralFourierError
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderPowers
public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroModulus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped FourierTransform
namespace DirichletWeylBound.ZeroPlusLargeRange
open DyadicPoisson NormalizedMinusEstimate TriplePhaseStationaryDyadic

/-- Every zero coordinate excludes both genuine signed stationary systems. -/
lemma offstationary {m : Fin 3 → ℝ} (hm : ∃i,m i=0) (s : ℝ) (n : DyadicSeries.Scale) :
    ActualCoshOffstationary.Offstationary s n m := by
  obtain ⟨i,hi⟩ := hm
  rw [ActualCoshOffstationary.offstationary_iff]
  exact ⟨i,Or.inl (by simp [hi])⟩

lemma weight_zero {m : Fin 3 → ℝ} (hm : ∃i,m i=0) (s : ℝ) (n : DyadicSeries.Scale) :
    StationaryFrequencyPartition.weight s n m=0 := by
  by_contra h
  have hb := StationaryFrequencyPartition.stationary_of_weight_ne_zero h
  obtain ⟨i,hi⟩ := hm
  have hl := hb.1 i
  simp only [frequencyParameters,hi,mul_zero] at hl
  norm_num at hl

lemma height_power {q L : ℝ} (hq : 1≤q) (n : DyadicSeries.Scale)
    (hscale : ∀i,scales n i≤q^L) : heightScale n≤q^(3*L) := by
  have hv : 1≤volumeScale n := SupportedZeroModulus.volume_one_le n
  have hroot : Real.sqrt (volumeScale n)≤volumeScale n := by
    apply (Real.sqrt_le_left (by positivity : 0≤volumeScale n)).mpr
    nlinarith
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have h0 := scales_pos n 0
  have h1 := scales_pos n 1
  have h2 := scales_pos n 2
  calc
    _ ≤ volumeScale n := hroot
    _ ≤ q^L*q^L*q^L := by unfold volumeScale;gcongr <;> first | positivity | exact hscale _
    _ = _ := by rw [← Real.rpow_add hq0,← Real.rpow_add hq0];congr 1;ring

/-- Uniform arbitrary saving for the true plus transform at every zero pattern.
Both full finite spectral mains and the actual full-order spectral remainder are included. -/
theorem exists_uniform_bound {L κ B : ℝ} (hκ : 0<κ) :
    ∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],∀χ : DirichletCharacter ℂ q,
      ∀T d c : ℝ,1≤T → T≤q → 0<d → 0<c → ∀n : DyadicSeries.Scale,
      (∀i,scales n i≤(q:ℝ)^L) → T^2*(q:ℝ)^κ≤argumentScale n c →
      ∀m : Fin 3 → ℝ,(∃i,m i=0) →
      ‖𝓕 (NormalizedDyadicWeight.plus χ T d c n) (TriplePhaseFourier.frequency c m)‖≤
        K*(q:ℝ)^(-B) := by
  obtain ⟨R,E,hE,hEb⟩ := ActualSpectralFourierError.exists_bound (B := B+3*L+4) hκ
  obtain ⟨N,hN⟩ := exists_nat_ge ((3*L+2+B)/κ)
  have hord : 3*L+2+B≤κ*((N:ℝ)+2) := by
    have hh := (div_le_iff₀ hκ).mp hN
    nlinarith
  obtain ⟨D,hD,hDb⟩ := SpectralSpatialOffstationary.exists_complement_bound R N
  refine ⟨2*D+E,by positivity,?_⟩
  intro q _ χ T d c hT hTq hd hc n hscale hX m hm
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : (0:ℝ)<q := by positivity
  have hH := heightScale_pos n
  have hHq := height_power hq1 n hscale
  have hT0 : 0≤T := by positivity
  have hqκ : 1≤(q:ℝ)^κ := Real.one_le_rpow hq1 hκ.le
  have hT2 : 1≤T^2 := one_le_pow₀ hT
  have hTX : T^2≤argumentScale n c := by nlinarith
  have hXX : (q:ℝ)^κ≤argumentScale n c := by nlinarith
  have hs (s : ℝ) (hss : s^2=1) :
      ‖SpectralStationaryExpansion.signedFourier R χ T d c s n m‖≤D*(q:ℝ)^(-B) := by
    have hb := hDb χ T d c s n m hT hd hc hss hTX
    rw [weight_zero hm,Complex.ofReal_zero,sub_zero,one_mul] at hb
    calc
      _ ≤ D*heightScale n*T^2*(argumentScale n c)^(-2-(N:ℝ)) := hb
      _ = D*(heightScale n*T^2*(argumentScale n c)^(-2-(N:ℝ))) := by ring
      _ ≤ D*(q:ℝ)^(3*L+2-κ*((N:ℝ)+2)) :=
        mul_le_mul_of_nonneg_left (StationaryRemainderPowers.pointwise N hq1 hH.le hHq hT0 hTq hXX) hD.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)) hD.le
  have he : ‖𝓕 (ActualSpectralPhysical.remainder R χ T d c n) (TriplePhaseFourier.frequency c m)‖≤E*(q:ℝ)^(-B) := by
    calc
      _ ≤ E*heightScale n*T^4*(q:ℝ)^(-(B+3*L+4)) := hEb χ T d c n hT hd hc hX _
      _ ≤ E*(q:ℝ)^(3*L)*(q:ℝ)^4*(q:ℝ)^(-(B+3*L+4)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_natCast (q:ℝ) 4]
        push_cast
        rw [mul_assoc E,← Real.rpow_add hq0,mul_assoc E,← Real.rpow_add hq0]
        congr 2
        ring
  have hid : 𝓕 (NormalizedDyadicWeight.plus χ T d c n) (TriplePhaseFourier.frequency c m)=
      SpectralStationaryExpansion.signedFourier R χ T d c 1 n m+
      SpectralStationaryExpansion.signedFourier R χ T d c (-1) n m+
      𝓕 (ActualSpectralPhysical.remainder R χ T d c n) (TriplePhaseFourier.frequency c m) := by
    simpa only [SpectralStationaryExpansion.signedFourier,TriplePhaseFourier.fourier_eq_integral]
      using CoshSpectralFiniteFourier.fourier_decomposition R χ hT hd hc n m
  rw [hid]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hs 1 (by norm_num)) (hs (-1) (by norm_num)))) he)).trans_eq (by ring)

end DirichletWeylBound.ZeroPlusLargeRange
