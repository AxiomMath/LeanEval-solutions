module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroUnitFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory
namespace DirichletWeylBound.AdmissibleShortZeroDyadicFourier
open ZeroFrequencySpatialScale TriplePhaseFourier DyadicPoisson DyadicRescale NormalizedMinusEstimate
open scoped FourierTransform

/-- The exact normalized dyadic Jacobian leaves Real.sqrt(N), retaining both true AFE scales and d. -/
theorem exists_minus_bound : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<d → 0<c → (∃i,m i=0) →
      ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n true) (frequency c m)‖≤
        (C*Δ*T*Real.sqrt (volumeScale n)/argumentScale n c)*decay (fun i=>m i*scales n i/c) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortZeroUnitFourier.exists_minus_bound
  refine ⟨C,hC,?_⟩
  intro q inst χ T Δ d c n m hΔ hDT hd hc hm
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := div_pos
    (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hX : 0<argumentScale n c := div_pos (sqrt_pos.mpr (volumeScale_pos n)) hc
  have hm' : ∃i,m i*scales n i/c=0 := by obtain ⟨i,hi⟩:=hm;exact ⟨i,by rw [hi,zero_mul,zero_div]⟩
  have h := hb χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c)
    (fun i=>m i*scales n i/c) hΔ hDT hY₁ hY₂ hX hm'
  rw [AdmissibleShortMinusSpatialIdentity.fourier_scale,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (sqrt_pos.mpr (volumeScale_pos n))]
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans_eq (by ring)

/-- Genuine arbitrary spatial decay for the literal PLUS zero-frequency kernel after exact rescaling. -/
theorem exists_plus_bound (k : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<d → 0<c → (∃i,m i=0) →
      ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n false) (frequency c m)‖≤
        (C*Δ*T*Real.sqrt (volumeScale n)/(argumentScale n c)^(k+2))*decay (fun i=>m i*scales n i/c) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortZeroUnitFourier.exists_plus_bound k
  refine ⟨C,hC,?_⟩
  intro q inst χ T Δ d c n m hΔ hDT hd hc hm
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := div_pos
    (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hX : 0<argumentScale n c := div_pos (sqrt_pos.mpr (volumeScale_pos n)) hc
  have hm' : ∃i,m i*scales n i/c=0 := by obtain ⟨i,hi⟩:=hm;exact ⟨i,by rw [hi,zero_mul,zero_div]⟩
  have h := hb χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c)
    (fun i=>m i*scales n i/c) hΔ hDT hY₁ hY₂ hX hm'
  rw [AdmissibleShortSpatialIdentity.fourier_scale,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (sqrt_pos.mpr (volumeScale_pos n))]
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans_eq (by ring)

/-- Both actual signs satisfy the sharp normalized zero-kernel bound on any explicit constant-factor physical shell. -/
theorem exists_shell_bound (κ : ℝ) (hκ : 0<κ) : ∃B : ℝ,0<B ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ),
      1≤T → 1≤Δ → Δ≤T → 0<d → 0<c → κ*T≤argumentScale n c → (∃i,m i=0) → ∀b : Bool,
      ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (frequency c m)‖≤
        (B*Δ*Real.sqrt (volumeScale n))*decay (fun i=>m i*scales n i/c) := by
  obtain ⟨A,hA,ha⟩ := exists_plus_bound 0
  obtain ⟨B,hB,hb⟩ := exists_minus_bound
  refine ⟨A/κ^2+B/κ,by positivity,?_⟩
  intro q inst χ T Δ d c n m hT hΔ hDT hd hc hX hm b
  have hT0 : 0<T := by linarith
  have hX0 : 0<argumentScale n c := (mul_pos hκ hT0).trans_le hX
  have hmdiv : T/argumentScale n c≤1/κ := (div_le_div_iff₀ hX0 hκ).mpr (by simpa only [one_mul,mul_comm] using hX)
  have hpdiv : T/(argumentScale n c)^2≤1/κ^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hX0) (sq_pos_of_pos hκ)).mpr
    have hsq := mul_self_le_mul_self (mul_pos hκ hT0).le hX
    have ht : T≤T^2 := by nlinarith
    have ht' := mul_le_mul_of_nonneg_left ht (sq_nonneg κ)
    nlinarith
  have hdecay : 0≤decay (fun i=>m i*scales n i/c) := by unfold decay;positivity
  cases b
  · have h := ha q χ T Δ d c n m hΔ hDT hd hc hm
    simp only [zero_add] at h
    apply h.trans
    calc
      _ = (A*(T/(argumentScale n c)^2))*Δ*Real.sqrt (volumeScale n)*decay (fun i=>m i*scales n i/c) := by ring
      _ ≤ (A/κ^2)*Δ*Real.sqrt (volumeScale n)*decay (fun i=>m i*scales n i/c) := by
        gcongr
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hpdiv hA.le
      _ ≤ _ := by
        gcongr
        linarith [div_nonneg hA.le (sq_nonneg κ),div_nonneg hB.le hκ.le]
  · have h := hb q χ T Δ d c n m hΔ hDT hd hc hm
    apply h.trans
    calc
      _ = (B*(T/argumentScale n c))*Δ*Real.sqrt (volumeScale n)*decay (fun i=>m i*scales n i/c) := by ring
      _ ≤ (B/κ)*Δ*Real.sqrt (volumeScale n)*decay (fun i=>m i*scales n i/c) := by
        gcongr
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hmdiv hB.le
      _ ≤ _ := by
        gcongr
        linarith [div_nonneg hA.le (sq_nonneg κ),div_nonneg hB.le hκ.le]

end DirichletWeylBound.AdmissibleShortZeroDyadicFourier
