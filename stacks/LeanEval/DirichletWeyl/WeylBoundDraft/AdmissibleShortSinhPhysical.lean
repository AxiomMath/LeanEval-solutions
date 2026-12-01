module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalMassBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhPhysical
open Complex Real MeasureTheory Set CoupledPoissonWeight DyadicPoisson DyadicRescale
open TriplePhaseFourier NormalizedMinusEstimate AdmissibleShortSinhPartition
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortPhysicalMassBound
open scoped FourierTransform

/-- Three literal original unit-transform pieces: nearzero, stationary, complement. -/
def unitPiece {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R : ℝ)(m : Fin 3→ℝ)(k : Fin 3) : ℂ :=
  ![unitNear χ T Δ Y₁ Y₂ X R m,unitRetained χ T Δ Y₁ Y₂ X R m,unitRemainder χ T Δ Y₁ Y₂ X R m] k

def fourierPiece {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ d c R : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ)(k : Fin 3) : ℂ :=
  (Real.sqrt (volumeScale n):ℂ)*unitPiece χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) R
    (fun i=>m i*scales n i/c) k

/-- The exact spatial Jacobian sqrt(volumeScale) multiplies every original MINUS piece. -/
lemma fourier_decomposition {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ d c : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hd : 0<d)(hc : 0<c)(R : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ) :
    𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n true) (frequency c m)=
      ∑k : Fin 3,fourierPiece χ T Δ d c R n m k := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := by
    unfold secondScale
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  rw [AdmissibleShortMinusSpatialIdentity.fourier_scale,unit_decomposition χ hΔ hDT hY₁ hY₂ hX R]
  simp [Fin.sum_univ_three,fourierPiece,unitPiece,mul_add]

def termPiece {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d R : ℝ)
    (n : DyadicSeries.Scale)(m : Frequency)(k : Fin 3) : ℂ :=
  (AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ true m*
    fourierPiece χ T Δ d ((q*r:ℕ):ℝ) R n (fun i=>(m i:ℝ)) k)/((q*r:ℕ):ℂ)

lemma norm_termPiece_le {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(T Δ d R : ℝ)
    (n : DyadicSeries.Scale)(m : Frequency)(k : Fin 3) :
    ‖termPiece (r:=r) χ T Δ d R n m k‖≤‖fourierPiece χ T Δ d ((q*r:ℕ):ℝ) R n (fun i=>(m i:ℝ)) k‖ := by
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  rw [termPiece,norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  exact (mul_le_mul_of_nonneg_right (ShortCompleteSumBound.norm_dualCoefficient_le χ true m)
    (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Exact original complete character sum and 1/c normalization on all three pieces. -/
lemma term_decomposition {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q){T Δ d : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hd : 0<d)(R : ℝ)(n : DyadicSeries.Scale)(m : Frequency) :
    AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n true m=∑k : Fin 3,termPiece (r:=r) χ T Δ d R n m k := by
  have hc : (0:ℝ)<(q*r:ℕ) := by exact_mod_cast NeZero.pos (q*r)
  have he : MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) m=
      frequency ((q*r:ℕ):ℝ) (fun i=>(m i:ℝ)) := by
    ext i
    simp [MultidimensionalPoisson.latticePoint,TriplePhaseFourier.frequency,div_eq_mul_inv,mul_comm]
  rw [AdmissibleShortDyadicPoisson.term,he,fourier_decomposition χ hΔ hDT hd hc R n]
  simp only [termPiece,Finset.mul_sum,Finset.sum_div]

def positivePiece {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d R : ℝ)
    (n : DyadicSeries.Scale)(r : ℕ+)(m : Frequency)(k : Fin 3) : ℂ :=
  letI : NeZero r.val := ⟨r.ne_zero⟩
  termPiece (r:=r.val) χ T Δ d R n m k

def familyPiece {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ R : ℝ)(M : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4))(k : Fin 3) : ℂ :=
  family q T M S (fun v e z=>positivePiece χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2
    (octant e (HActualMellin.frequency z)) k)

/-- Every selected original positive H family, including the retained resonance band,
splits into these three actual pieces before any principal/nonprincipal projection. -/
theorem family_decomposition {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(R : ℝ)(M : ℕ)(S : DyadicTailSummation.Index→Finset (Index 4)) :
    (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
      ∑a∈S v,AdmissibleShortPhysicalSpectrum.series χ true T Δ M v e a)=
      familyPiece χ T Δ R M S 0+familyPiece χ T Δ R M S 1+familyPiece χ T Δ R M S 2 := by
  rw [original_eq χ hχ,familyPiece,familyPiece,familyPiece,←family_add,←family_add]
  apply congrArg (family q T M S)
  funext v e z
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  simpa only [Fin.sum_univ_three,positivePiece,AdmissibleShortDyadicPoisson.positiveTerm] using
    term_decomposition (r:=z.2.2.val) χ hΔ hDT (by positivity) R v.2
    (octant e (HActualMellin.frequency z))

end DirichletWeylBound.AdmissibleShortSinhPhysical
