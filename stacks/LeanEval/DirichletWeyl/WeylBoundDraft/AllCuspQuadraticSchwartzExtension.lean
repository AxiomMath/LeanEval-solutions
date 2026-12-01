module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticSchwartzSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSchwartzExtension

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticSchwartzExtension
open Classical Complex MeasureTheory Filter Topology CompactSmoothL2Tests AllCuspLogPackets
open AllCuspWeightedCompactGram AllCuspSchwartzExtension AllCuspQuadraticSchwartzSynthesis
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma approximant_add (g h : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) :
    approximant χ (g+h) n=approximant χ g n+approximant χ h n := by
  simp only [approximant,tests_add,map_add]

lemma approximant_smul (c : ℂ) (g : SingularCusp χ→SchwartzMap ℝ ℂ) (n : ℕ) :
    approximant χ (c•g) n=c•approximant χ g n := by
  simp only [approximant,tests_smul,map_smul]

lemma wave_add (hχ : χ^2=1) (g h : SingularCusp χ→SchwartzMap ℝ ℂ) :
    wave χ (g+h)=wave χ g+wave χ h := by
  apply tendsto_nhds_unique (tendsto_wave χ hχ (g+h))
  change Tendsto (fun n=>approximant χ (g+h) n) atTop _
  simpa only [approximant_add] using (tendsto_wave χ hχ g).add (tendsto_wave χ hχ h)

lemma wave_smul (hχ : χ^2=1) (c : ℂ) (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    wave χ (c•g)=c•wave χ g := by
  apply tendsto_nhds_unique (tendsto_wave χ hχ (c•g))
  change Tendsto (fun n=>approximant χ (c•g) n) atTop _
  simpa only [approximant_smul] using (tendsto_wave χ hχ g).const_smul c

/-- Complex linearity of the genuine Schwartz extension in the original Hilbert space. -/
def linear (hχ : χ^2=1) : (SingularCusp χ→SchwartzMap ℝ ℂ)→ₗ[ℂ] CompactQuotientL2.DomainL2 q where
  toFun := wave χ
  map_add' := wave_add χ hχ
  map_smul' := wave_smul χ hχ

/-- The Schwartz limit agrees exactly with the original compact Poincare synthesis. -/
lemma wave_eq_synthesis (hχ : χ^2=1) (g : SingularCusp χ→space) :
    wave χ (fun i=>schwartz (g i))=AllCuspQuadraticSynthesisLinear.linear χ g := by
  apply tendsto_nhds_unique (tendsto_wave χ hχ (fun i=>schwartz (g i)))
  apply (tendsto_const_nhds (x:=AllCuspQuadraticSynthesisLinear.linear χ g)).congr'
  filter_upwards [eventually_tests χ g] with n hn
  simp only [approximant,hn]

end DirichletWeylBound.AllCuspQuadraticSchwartzExtension
