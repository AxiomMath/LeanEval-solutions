module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalClassicalGaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalMaassCentralReality

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalClassicalTwistLSeries
open Complex Set Filter OriginalCubicSpectralBasis
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Normalize the actual signed coefficients of the finite geometric twist. -/
def coefficient (b : Basis χ) (i : b.ι) (n : ℕ) : ℂ :=
  OriginalSignedTwistedCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) n /
    OriginalSignedTwistedCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1

lemma coefficient_eq (b : Basis χ) (i : b.ι) (n : ℕ) : coefficient b i n=
    OriginalHeckeNormalization.coefficient χ (b.vector i) (b.lam i) (b.he i) n := by
  simp only [coefficient,OriginalSignedTwistedCoefficients.coefficient,Int.cast_natCast,
    Int.cast_one,map_one,one_mul]
  exact (OriginalHeckeNormalization.coefficient_eq χ (b.vector i) (b.lam i) (b.he i) n).symm

lemma bad (b : Basis χ) (i : b.ι) {n : ℕ} (hn : ¬n.Coprime q) : coefficient b i n=0 := by
  rw [coefficient_eq]
  exact OriginalHeckeNormalization.coefficient_bad χ (b.vector i) (b.lam i) (b.he i) hn

lemma right_half_plane (hχ : χ.IsPrimitive) (b : Basis χ) (i : b.ι) {s : ℂ} (hs : 3<s.re) :
    OriginalTwistCompletion.LFunction χ (b.vector i) (b.lam i) (b.he i) (b.parity i:ℂ) s=
      LSeries (coefficient b i) s := by
  have h := OriginalTwistIdentification.LFunction_eq χ hχ (b.vector i) (b.lam i) (b.he i)
    (b.e i).property (fun p => b.μ p i) (fun p hp hpq => b.prime p hp hpq i)
    (b.parity i:ℂ) (b.reflection i) (b.positive i).le (OriginalMaassCentralReality.parity_sq b i) hs
  exact h.trans (congrArg (fun A => LSeries A s) (funext (coefficient_eq b i))).symm

/-- Any entire continuation of these actual normalized geometric coefficients is the existing L-function. -/
lemma unique_continuation (hχ : χ.IsPrimitive) (b : Basis χ) (i : b.ι)
    {L : ℂ→ℂ} (hL : Differentiable ℂ L)
    (hDir : ∀s : ℂ,3<s.re →L s=LSeries (coefficient b i) s) :
    L=OriginalTwistCompletion.LFunction χ (b.vector i) (b.lam i) (b.he i) (b.parity i:ℂ) := by
  have hactual := OriginalTwistAnalytic.LFunction_differentiable χ (b.vector i) (b.lam i)
    (b.he i) (b.e i).property (b.parity i:ℂ) (OriginalMaassCentralReality.parity_sq b i)
  have hf : AnalyticOnNhd ℂ L univ := hL.differentiableOn.analyticOnNhd isOpen_univ
  have hg := hactual.differentiableOn.analyticOnNhd isOpen_univ
  funext s
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (show (4:ℂ)∈univ from mem_univ _) ?_ (mem_univ s)
  refine eventually_of_mem ?_ (fun z (hz : 3<z.re) => ?_)
  · exact (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : 3<(4:ℂ).re)
  · exact (hDir z hz).trans (right_half_plane hχ b i hz).symm

end DirichletWeylBound.OriginalClassicalTwistLSeries
