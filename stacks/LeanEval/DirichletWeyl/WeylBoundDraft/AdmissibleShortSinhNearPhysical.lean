module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearPhysical
open Complex Real MeasureTheory CoupledPoissonWeight
open NormalizedMinusEstimate DyadicPoisson DyadicRescale AdmissibleShortSinhPhysical

/-- The original spatial Jacobian cancels the exact nearzero resonance width.
The bound is uniform in the cutoff radius and in every real frequency. -/
theorem exists_fourier_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c R : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<d → 0<c →
      ‖fourierPiece χ T Δ d c R n m 0‖≤C*Δ*T*c := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearMass.exists_bound
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ d c R n m hΔ hDT hd hc
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hV : 0<Real.sqrt (volumeScale n) := Real.sqrt_pos.mpr (volumeScale_pos n)
  have hX : 0<argumentScale n c := div_pos hV hc
  have h := hb χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) R
    (fun i=>m i*scales n i/c) hΔ hDT hY₁ hY₂ hX
  simp only [fourierPiece,unitPiece,Matrix.cons_val_zero,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hV]
  apply (mul_le_mul_of_nonneg_left h hV.le).trans_eq
  unfold argumentScale
  field_simp

/-- The complete original character coefficient and 1/c factor are retained in the
nearzero arithmetic term. This elementary estimate does not use a prime-field input. -/
theorem exists_term_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T Δ d R : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3→ℤ),
      1≤Δ → Δ≤T → 0<d →
      ‖termPiece (r:=r) χ T Δ d R n m 0‖≤C*Δ*T*((q*r:ℕ):ℝ) := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_bound
  refine ⟨C,hC,?_⟩
  intro q r iq ir χ T Δ d R n m hΔ hDT hd
  exact (norm_termPiece_le χ T Δ d R n m 0).trans
    (hb χ T Δ d ((q*r:ℕ):ℝ) R n (fun i=>(m i:ℝ)) hΔ hDT hd
      (by exact_mod_cast NeZero.pos (q*r)))

/-- An actual resonant term has size C Delta times its original spatial Jacobian,
uniformly in radius and all integer frequencies. -/
theorem exists_middle_term_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (T Δ d R : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3→ℤ),
      1≤Δ → Δ≤T → 0<d → T/(64*Real.pi)≤argumentScale n ((q*r:ℕ):ℝ) →
      ‖termPiece (r:=r) χ T Δ d R n m 0‖≤C*Δ*Real.sqrt (volumeScale n) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortSinhNearMass.exists_middle_bound
  refine ⟨C,hC,?_⟩
  intro q r iq ir χ T Δ d R n m hΔ hDT hd hTX
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hV : 0<Real.sqrt (volumeScale n) := Real.sqrt_pos.mpr (volumeScale_pos n)
  have hX : 0<argumentScale n ((q*r:ℕ):ℝ) := div_pos hV hc
  have h := hb χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n ((q*r:ℕ):ℝ)) R
    (fun i=>(m i:ℝ)*scales n i/((q*r:ℕ):ℝ)) hΔ hDT hY₁ hX hY₂ hTX
  apply (norm_termPiece_le χ T Δ d R n m 0).trans
  simp only [fourierPiece,unitPiece,Matrix.cons_val_zero,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hV]
  exact (mul_le_mul_of_nonneg_left h hV.le).trans_eq (by ring)
end DirichletWeylBound.AdmissibleShortSinhNearPhysical
