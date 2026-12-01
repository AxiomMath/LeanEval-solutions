module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadFrequencyMask

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.AdmissibleShortBroadHBoundary
open ProductMellin HOctantPoisson BroadFourCutoffBoundary

def frequencyCutoff (N : Fin 4→ℕ) (x : Space 4) : ℝ :=
  BroadIntegerCutoff.scalar (N 3) (x 3)*(frequencyBroad N x-frequencyOriginal N x)

def modulusCutoff (N : Fin 4→ℕ) (x : Space 4) : ℝ :=
  frequencyOriginal N x*BroadIntegerCutoff.error (N 3) (x 3)

lemma cutoff_split (N : Fin 4→ℕ) (x : Space 4) :
    BroadFourCutoff.error N x=frequencyCutoff N x+modulusCutoff N x := split N x

lemma cutoff_nonneg (N : Fin 4→ℕ) (x : Space 4) :
    0≤frequencyCutoff N x ∧ 0≤modulusCutoff N x :=
  ⟨mul_nonneg (BroadIntegerCutoff.nonneg _ _) (frequency_error_bounds N x).1,
    mul_nonneg (frequency_nonneg N x) (BroadIntegerCutoff.error_nonneg _ _)⟩

lemma cutoff_le_broad (N : Fin 4→ℕ) (x : Space 4) :
    frequencyCutoff N x≤BroadFourCutoff.value N x ∧ modulusCutoff N x≤BroadFourCutoff.value N x := by
  have hn := cutoff_nonneg N x
  have hp : 0≤PositiveFourCutoff.value N x := Finset.prod_nonneg (fun _i _=>PositiveIntegerCutoff.nonneg _ _)
  have hs := cutoff_split N x
  unfold BroadFourCutoff.error at hs
  constructor <;> linarith

def frequency {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) : Space 4→ℂ :=
  AdmissibleShortBroadHProfile.withCutoff χ b T Δ v e
    (frequencyCutoff (AdmissibleShortHFullFamily.cutoffs q T M))

def modulus {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) : Space 4→ℂ :=
  AdmissibleShortBroadHProfile.withCutoff χ b T Δ v e
    (modulusCutoff (AdmissibleShortHFullFamily.cutoffs q T M))

/-- Literal boundary profiles split before any Mellin or arithmetic projection. -/
lemma boundary_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) :
    AdmissibleShortBroadHProfile.boundary χ b T Δ M v e=
      frequency χ b T Δ M v e+modulus χ b T Δ M v e := by
  funext x
  simp only [Pi.add_apply]
  unfold AdmissibleShortBroadHProfile.boundary frequency modulus
    AdmissibleShortBroadHProfile.withCutoff AdmissibleShortHProfile.weight
  rw [cutoff_split]
  push_cast
  ring

lemma original_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) :
    AdmissibleShortHFullFamily.profile χ b T Δ M v e=
      AdmissibleShortBroadHProfile.broad χ b T Δ M v e-
        frequency χ b T Δ M v e-modulus χ b T Δ M v e := by
  rw [AdmissibleShortBroadHProfile.original_eq,boundary_eq,sub_add_eq_sub_sub]

lemma abs_signed (b : Bool)(n : ℕ+) : |(signed b n:ℝ)|=(n.val:ℝ) := by
  have h := congrArg (fun x : ℕ=>(x:ℝ)) (natAbs_signed b n)
  simpa only [Nat.cast_natAbs,Int.cast_abs] using h

lemma point_octant (e : Signs)(z : GlobalHSeries.Index) :
    BroadFrequencyMask.point (z.2.2.val:ℝ) (octant e (HActualMellin.frequency z))=HSeriesMellin.point z := by
  ext i
  fin_cases i <;> simp [BroadFrequencyMask.point,HSeriesMellin.point,HActualMellin.frequency,octant,abs_signed]

/-- The literal frequency H boundary samples the already bounded original frequency mask. -/
lemma sampled_frequency {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (frequency χ b T Δ M v e) z=
      AdmissibleShortHFullFamily.coefficient q v*
        (BroadFrequencyMask.mask q T M (z.2.2.val:ℝ) (octant e (HActualMellin.frequency z)):ℂ)*
          AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
            (octant e (HActualMellin.frequency z)) := by
  rw [frequency,AdmissibleShortBroadHProfile.sampled_withCutoff χ hχ]
  unfold BroadFrequencyMask.mask
  rw [point_octant]
  rfl
end DirichletWeylBound.AdmissibleShortBroadHBoundary
