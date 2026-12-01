module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveFourReindex

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHFinite
open HOctantPoisson GlobalHSeries
open scoped ContDiff

/-- A literal finite-prefix profile for the original NEWshort transform. -/
def profile {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)
    (e : Signs)(N : Fin 4→ℕ) : ProductMellin.Space 4→ℂ :=
  AdmissibleShortHProfile.weight χ b T Δ d n e (PositiveFourCutoff.value N)

lemma smooth {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T : ℝ)
    {Δ d : ℝ}(hΔ : 0<Δ)(hd : 0<d)(n : DyadicSeries.Scale)(e : Signs)(N : Fin 4→ℕ) :
    ContDiff ℝ ∞ (profile χ b T Δ d n e N) :=
  AdmissibleShortHProfile.smooth χ b T hΔ hd n e (PositiveFourCutoff.smooth N)
    (fun _=>by norm_num) (PositiveFourCutoff.support N)

lemma support {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)
    (e : Signs)(N : Fin 4→ℕ) : Function.support (profile χ b T Δ d n e N)⊆
      ProductMellin.box (fun _=>1/2) (fun i=>(N i:ℝ)+1) :=
  (AdmissibleShortHProfile.support_subset χ b T Δ d n e _).trans (PositiveFourCutoff.support N)

/-- Exact finite family of actual nonzero Poisson terms; there is no assumed profile decomposition. -/
theorem sum_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)(e : Signs)(N : Fin 4→ℕ) :
    (∑v∈PositiveFourReindex.box N,AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b v.2.2
      (octant e (HActualMellin.frequency v)))=
      ∑'v : Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (profile χ b T Δ d n e N) v := by
  rw [←PositiveFourReindex.tsum_cutoff N]
  apply tsum_congr
  intro v
  exact AdmissibleShortHProfile.sampled_eq χ hχ b T Δ d n e _ v

/-- The complement nonunit contribution is explicitly retained and is identically zero. -/
def nonunitResidual {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(e : Signs)(N : Fin 4→ℕ) : ℂ :=
  ∑v∈PositiveFourReindex.box N,if ¬v.1.1.val.Coprime v.2.2.val then
    AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b v.2.2 (octant e (HActualMellin.frequency v)) else 0

lemma nonunitResidual_eq_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ d : ℝ)(n : DyadicSeries.Scale)(e : Signs)(N : Fin 4→ℕ) :
    nonunitResidual χ b T Δ d n e N=0 := by
  classical
  apply Finset.sum_eq_zero
  intro v hv
  by_cases h : ¬v.1.1.val.Coprime v.2.2.val
  · rw [ite_eq_left h]
    let : NeZero v.2.2.val := ⟨v.2.2.ne_zero⟩
    apply AdmissibleShortHArithmetic.term_eq_zero_nonunit χ hχ
    have he : (octant e (HActualMellin.frequency v) 0).natAbs=v.1.1.val := natAbs_signed _ _
    simpa only [he] using h
  · rw [ite_eq_right h]

end DirichletWeylBound.AdmissibleShortHFinite
