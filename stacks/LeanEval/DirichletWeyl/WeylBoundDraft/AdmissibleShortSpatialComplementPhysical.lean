module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSpatialComplementIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCompleteSumBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSpatialComplementPhysical
open Complex Real MeasureTheory CoupledPoissonWeight DyadicPoisson DyadicRescale
open TriplePhaseFourier NormalizedMinusEstimate AdmissibleShortSpatialComplementIdentity
open scoped FourierTransform

def retainedFourier {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ) : ℂ :=
  (Real.sqrt (volumeScale n):ℂ)*unitRetained χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c)
    (fun i=>m i*scales n i/c)

def remainderFourier {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ) : ℂ :=
  (Real.sqrt (volumeScale n):ℂ)*unitRemainder χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c)
    (fun i=>m i*scales n i/c)

/-- Actual PLUS Fourier decomposition with the exact original spatial Jacobian. -/
lemma decomposition {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ d c : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hd : 0<d)(hc : 0<c)(n : DyadicSeries.Scale)(m : Fin 3→ℝ) :
    𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n false) (frequency c m)=
      retainedFourier χ T Δ d c n m+remainderFourier χ T Δ d c n m := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  rw [AdmissibleShortSpatialIdentity.fourier_scale,
    unit_decomposition χ hΔ hDT hY₁ hY₂ hX,retainedFourier,remainderFourier,mul_add]

/-- Uniform arbitrary spatial saving for the literal original PLUS Fourier remainder. -/
theorem exists_fourier_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<d → 0<c → 1≤argumentScale n c →
      ‖remainderFourier χ T Δ d c n m‖≤C*Δ*T*Real.sqrt (volumeScale n)*(argumentScale n c)^(-(N:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_unit_bound N
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ d c n m hΔ hDT hd hc hX
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  rw [remainderFourier,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left
    (hb χ T Δ _ _ _ _ hΔ hDT hY₁ hY₂ hX) (Real.sqrt_nonneg _)).trans_eq (by ring)

def retainedTerm {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(m : HOctantPoisson.Frequency) : ℂ :=
  (AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ false m*
    retainedFourier χ T Δ d ((q*r:ℕ):ℝ) n (fun i=>(m i:ℝ)))/((q*r:ℕ):ℂ)

def remainderTerm {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(m : HOctantPoisson.Frequency) : ℂ :=
  (AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ false m*
    remainderFourier χ T Δ d ((q*r:ℕ):ℝ) n (fun i=>(m i:ℝ)))/((q*r:ℕ):ℂ)

/-- The complete-sum normalization bounds the actual remainder, not an assumed projection tail. -/
lemma norm_remainderTerm_le {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(m : HOctantPoisson.Frequency) :
    ‖remainderTerm (r:=r) χ T Δ d n m‖≤‖remainderFourier χ T Δ d ((q*r:ℕ):ℝ) n (fun i=>(m i:ℝ))‖ := by
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  rw [remainderTerm,norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  exact (mul_le_mul_of_nonneg_right (ShortCompleteSumBound.norm_dualCoefficient_le χ false m) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Exact original PLUS Poisson term split, preserving its complete arithmetic coefficient. -/
lemma term_decomposition {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q){T Δ d : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hd : 0<d)(n : DyadicSeries.Scale)(m : HOctantPoisson.Frequency) :
    AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n false m=
      retainedTerm (r:=r) χ T Δ d n m+remainderTerm (r:=r) χ T Δ d n m := by
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  have he : MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m=
      frequency ((q*r:ℕ):ℝ) (fun i=>(m i:ℝ)) := by
    ext i
    simp [MultidimensionalPoisson.latticePoint,frequency,div_eq_mul_inv,mul_comm]
  rw [AdmissibleShortDyadicPoisson.term,he,decomposition χ hΔ hDT hd hc n,
    retainedTerm,remainderTerm,mul_add,add_div]

/-- Original signed Poisson remainder has every spatial saving, at every lattice frequency. -/
theorem exists_term_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q r : ℕ)[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)(n : DyadicSeries.Scale),
      1≤Δ → Δ≤T → 0<d → 1≤argumentScale n ((q*r:ℕ):ℝ) → ∀m : HOctantPoisson.Frequency,
      ‖remainderTerm (r:=r) χ T Δ d n m‖≤
        C*Δ*T*Real.sqrt (volumeScale n)*(argumentScale n ((q*r:ℕ):ℝ))^(-(N:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_bound N
  refine ⟨C,hC,?_⟩
  intro q r iq ir χ T Δ d n hΔ hDT hd hX m
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  exact (norm_remainderTerm_le χ T Δ d n m).trans (hb q χ T Δ d _ n _ hΔ hDT hd hc hX)

end DirichletWeylBound.AdmissibleShortSpatialComplementPhysical
