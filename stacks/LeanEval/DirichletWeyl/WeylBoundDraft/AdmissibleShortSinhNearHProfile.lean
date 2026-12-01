module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhBroadPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearFrequencyMask

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearHProfile
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortSinhPhysical

/-- Literal signed H frequencies before physical Fourier normalization. -/
def realFrequency (e : Signs) (x : Space 4) : Fin 3→ℝ := fun i=>HActualMellin.realSigns e i*x i.castSucc

def normalizedFrequency (q : ℕ) (n : DyadicSeries.Scale) (e : Signs) (x : Space 4) : Fin 3→ℝ :=
  fun i=>realFrequency e x i*DyadicPoisson.scales n i/((q:ℝ)*x 3)

/-- Actual original H profile of one literal sinh-transform piece, with the original
broad/dyadic cutoff specified as psi. Complete arithmetic normalization is unchanged. -/
def piece {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ R : ℝ) (v : DyadicTailSummation.Index)
    (e : Signs) (ψ : Space 4→ℝ) (j : Fin 3) (x : Space 4) : ℂ :=
  AdmissibleShortHFullFamily.coefficient q v*(ψ x:ℂ)*AdmissibleShortHProfile.normalization χ true x*
    JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign true e) x*
      fourierPiece χ T Δ ((v.1+1:ℕ):ℝ) ((q:ℝ)*x 3) R v.2 (realFrequency e x) j

/-- Genuine smooth low-frequency mask applied to the original nearzero H profile. -/
def low {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ R L : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4) (x : Space 4) : ℂ :=
  SinhNearFrequencyMask.mask L (normalizedFrequency q v.2 e x)*
    piece χ T Δ R v e (fun x=>weight k x*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x) 0 x

lemma realFrequency_point (e : Signs) (z : GlobalHSeries.Index) :
    realFrequency e (HSeriesMellin.point z)=(fun i=>(octant e (HActualMellin.frequency z) i:ℝ)) := by
  funext i
  simp only [realFrequency,octant,SignedPoissonMellin.signed_real,HActualMellin.realSigns]
  fin_cases i <;> rfl

/-- Test-independent complete-sum normalization holds for every literal spatial piece. -/
lemma termPiece_eq_H {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ d R : ℝ) (n : DyadicSeries.Scale) (m : Fin 3→ℤ) (j : Fin 3) :
    termPiece (r:=r) χ T Δ d R n m j=
      AdmissibleShortHArithmetic.multiplier χ true/((q:ℂ)*((q*r:ℕ):ℂ)^2)*
        (AdmissibleShortHArithmetic.coefficient χ true m r*AdmissibleShortHArithmetic.phase (q:=q) (r:=r) true m*
          fourierPiece χ T Δ d ((q*r:ℕ):ℝ) R n (fun i=>(m i:ℝ)) j) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hc : ((q*r:ℕ):ℂ)≠0 := by exact_mod_cast NeZero.ne (q*r)
  rw [AdmissibleShortHArithmetic.coefficient_phase χ hχ]
  unfold termPiece
  symm
  calc
    _ = (AdmissibleShortHArithmetic.multiplier χ true*AdmissibleShortHArithmetic.multiplier χ true)*
        ((AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ true m*
          fourierPiece χ T Δ d ((q*r:ℕ):ℝ) R n (fun i=>(m i:ℝ)) j)/((q*r:ℕ):ℂ)) := by field_simp
    _ = _ := by rw [AdmissibleShortHArithmetic.multiplier_sq,one_mul]

/-- Exact sample of the literal H profile recovers the original arithmetic piece. -/
lemma sampled_piece {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ R : ℝ) (v : DyadicTailSummation.Index) (e : Signs) (ψ : Space 4→ℝ)
    (j : Fin 3) (z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e) (piece χ T Δ R v e ψ j) z=
      AdmissibleShortHFullFamily.coefficient q v*(ψ (HSeriesMellin.point z):ℂ)*
        positivePiece χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2 (octant e (HActualMellin.frequency z)) j := by
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  simp only [positivePiece,termPiece_eq_H χ hχ,AdmissibleShortHProfile.coefficient_point,
    AdmissibleShortHProfile.phase_point,HSeriesMellin.weightedTerm,piece,AdmissibleShortHProfile.normalization,
    HActualMellin.modulus_point,realFrequency_point]
  push_cast
  ring

/-- The smooth low-frequency H profile is a literal mask of the unchanged original
nearzero Poisson term, retaining all broad/dyadic factors and complete characters. -/
lemma sampled_low {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ R L : ℝ) (M : ℕ) (v : DyadicTailSummation.Index) (e : Signs) (k : Index 4)
    (z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e) (low χ T Δ R L M v e k) z=
      SinhNearFrequencyMask.mask L (normalizedFrequency q v.2 e (HSeriesMellin.point z))*
        (AdmissibleShortHFullFamily.coefficient q v*
          ((weight k (HSeriesMellin.point z)*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℝ):ℂ)*
          positivePiece χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2 (octant e (HActualMellin.frequency z)) 0) := by
  have he := sampled_piece χ hχ T Δ R v e
    (fun x=>weight k x*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x) 0 z
  calc
    _ = SinhNearFrequencyMask.mask L (normalizedFrequency q v.2 e (HSeriesMellin.point z))*
      HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e)
        (piece χ T Δ R v e (fun x=>weight k x*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) x) 0) z := by
          unfold HSeriesMellin.weightedTerm low
          ring
    _ = _ := by rw [he]
end DirichletWeylBound.AdmissibleShortSinhNearHProfile
