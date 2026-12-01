module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalMassBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusResonance

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhBroadPhysical
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortSinhPhysical AdmissibleShortBroadPhysicalMassBound

/-- Literal original broad H-family applied to each actual sinh-transform piece. -/
def familyPiece {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ R : ℝ) (M : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4)) (k : Fin 3) : ℂ :=
  family q T M S (fun v e z=>positivePiece χ T Δ ((v.1+1:ℕ):ℝ) R v.2 z.2.2
    (octant e (HActualMellin.frequency z)) k)

/-- Exact broad family decomposition before any principal/nonprincipal projection.
The broad multiplier, original character sum and zero-free H samples are unchanged. -/
theorem family_decomposition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T Δ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (R : ℝ) (M : ℕ)
    (S : DyadicTailSummation.Index→Finset (Index 4)) :
    (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
      ∑a∈S v,AdmissibleShortBroadPhysicalSpectrum.series χ true T Δ M v e a)=
      familyPiece χ T Δ R M S 0+familyPiece χ T Δ R M S 1+familyPiece χ T Δ R M S 2 := by
  rw [original_eq χ hχ,familyPiece,familyPiece,familyPiece,←family_add,←family_add]
  apply congrArg (family q T M S)
  funext v e z
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  simpa only [Fin.sum_univ_three,positivePiece,AdmissibleShortDyadicPoisson.positiveTerm] using
    term_decomposition (r:=z.2.2.val) χ hΔ hDT (by positivity) R v.2
      (octant e (HActualMellin.frequency z))

/-- The true broad middle-band mass preserves the same physical resonance endpoints. -/
lemma middle_argument {q : ℕ} [NeZero q] (T : ℝ) (M K : ℕ)
    (v : DyadicTailSummation.Index) (z : GlobalHSeries.Index)
    (hm : AdmissibleShortBroadPhysicalMass.mass (AdmissibleShortHFullFamily.cutoffs q T M)
      (AdmissibleShortMinusResonance.middle q T K v) z≠0) :
    T/(64*Real.pi)≤NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ) ∧
      NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ)≤16*T := by
  have hmass : AdmissibleShortPhysicalMass.mass (AdmissibleShortMinusResonance.middle q T K v) z≠0 := by
    intro he
    exact hm (by simp only [AdmissibleShortBroadPhysicalMass.mass,he,mul_zero])
  obtain ⟨k,hk,hweight⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmass
  have hx : HSeriesMellin.point z∈Function.support (packet (fun _=>1) k) := by
    simpa only [Function.mem_support,packet,mul_one,ne_eq,Complex.ofReal_eq_zero] using hweight
  have hb := AdmissibleShortPhysicalBranches.support_physicalX (q:=q) v hx
  have hc := (Finset.mem_filter.mp hk).2
  have hu : AdmissibleShortPhysicalBranches.physicalX q v k≤8*T := le_of_not_gt hc.1
  have hl : T/(32*Real.pi)≤AdmissibleShortPhysicalBranches.physicalX q v k := le_of_not_gt hc.2
  rw [AdmissibleShortSmallXSum.argument_eq]
  have he : T/(32*Real.pi)/2=T/(64*Real.pi) := by ring
  constructor <;> linarith [hb.1,hb.2]
end DirichletWeylBound.AdmissibleShortSinhBroadPhysical
