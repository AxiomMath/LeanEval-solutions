module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RealPoissonPrefix
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFiniteRestriction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHFullFamily
open HOctantPoisson GlobalHSeries AdmissibleShortFiniteRestriction
open scoped ContDiff

/-- The exact original d-weight including d-coprimality. -/
def coefficient (q : ℕ)(v : DyadicTailSummation.Index) : ℂ :=
  if (v.1+1).Coprime q then (PrimalOuterDecay.coefficient (v.1+1):ℂ) else 0

def modulusCutoff (q : ℕ)(T : ℝ)(M : ℕ) : ℕ := ⌊((q:ℝ)*T)^modulusOrder M/(q:ℝ)⌋₊

def frequencyCutoff (q : ℕ)(T : ℝ)(M : ℕ) : ℕ := ⌊((q:ℝ)*T)^(frequencyExponent M:ℝ)⌋₊

def cutoffs (q : ℕ)(T : ℝ)(M : ℕ) : Fin 4→ℕ :=
  ![frequencyCutoff q T M,frequencyCutoff q T M,frequencyCutoff q T M,modulusCutoff q T M]

/-- Literal NEWshort profile for a retained d/dyadic-scale index and frequency octant. -/
def profile {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(x : ProductMellin.Space 4) : ℂ :=
  coefficient q v*AdmissibleShortHFinite.profile χ b T Δ ((v.1+1:ℕ):ℝ) v.2 e (cutoffs q T M) x

lemma smooth {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T : ℝ)
    {Δ : ℝ}(hΔ : 0<Δ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs) :
    ContDiff ℝ ∞ (profile χ b T Δ M v e) :=
  contDiff_const.mul (AdmissibleShortHFinite.smooth χ b T hΔ (by positivity) v.2 e _)

lemma support {q : ℕ}(χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) : Function.support (profile χ b T Δ M v e)⊆
      ProductMellin.box (fun _=>1/2) (fun i=>(cutoffs q T M i:ℝ)+1) := by
  intro x hx
  apply AdmissibleShortHFinite.support χ b T Δ ((v.1+1:ℕ):ℝ) v.2 e _
  intro he
  exact hx (by unfold profile; rw [he,mul_zero])

lemma weightedTerm {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(z : Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (profile χ b T Δ M v e) z=
      coefficient q v*HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortHFinite.profile χ b T Δ ((v.1+1:ℕ):ℝ) v.2 e (cutoffs q T M)) z := by
  unfold HSeriesMellin.weightedTerm profile
  ring

lemma finiteBlock {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)
    (M : ℕ)(v : DyadicTailSummation.Index) :
    AdmissibleShortFiniteBlocks.finiteBlock (r:=r) χ T Δ (frequencyExponent M) b v=
      coefficient q v*∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(frequencyExponent M:ℝ)),
        AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m := by
  unfold AdmissibleShortFiniteBlocks.finiteBlock coefficient
  split_ifs <;> simp

/-- The exact zero-frequency contribution of the original finite d/dyadic family. -/
def zeroResidual {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),coefficient q v*
    AdmissibleShortHDecomposition.zeroResidual χ b T Δ ((v.1+1:ℕ):ℝ) v.2
      (modulusCutoff q T M) (frequencyCutoff q T M)

/-- The finiteNEW profile-decomposition premise is proved for the literal original finite restriction. -/
theorem finite_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(hQ : 0≤(q:ℝ)*T) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=zeroResidual χ b T Δ M+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,∑'z : Index,
        HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (profile χ b T Δ M v e) z := by
  classical
  unfold AdmissibleShortFiniteRestriction.finite
  rw [Finset.sum_comm]
  simp_rw [finiteBlock,←Finset.mul_sum,RealPoissonPrefix.actual_sum χ b T Δ _ _ hQ]
  have he (v : DyadicTailSummation.Index) := AdmissibleShortHDecomposition.finite_eq χ hχ b T Δ
    ((v.1+1:ℕ):ℝ) v.2 (modulusCutoff q T M) (frequencyCutoff q T M)
  change (∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),coefficient q v*
    AdmissibleShortHDecomposition.finite χ b T Δ ((v.1+1:ℕ):ℝ) v.2
      (modulusCutoff q T M) (frequencyCutoff q T M))=_
  simp_rw [he,mul_add,Finset.mul_sum]
  rw [Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro e he
  simp only [weightedTerm,tsum_mul_left,cutoffs]

end DirichletWeylBound.AdmissibleShortHFullFamily
