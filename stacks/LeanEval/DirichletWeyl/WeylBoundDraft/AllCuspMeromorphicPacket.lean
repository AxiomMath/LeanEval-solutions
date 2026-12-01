module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspContinuedGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactReflectedLaplace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspMeromorphicPacket
open Complex AllCuspLogPackets AllCuspComplexLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The exact continued compact-packet integrand, with original source/target order. -/
def kernel (i j : SingularCusp χ) (g h : Test) (s : ℂ) : ℂ :=
  CompactReflectedLaplace.pair g.val h.val s*AllCuspScatteringContinuation.continued χ j i s

lemma pair_angular (g h : Test) (σ t : ℝ) :
    CompactReflectedLaplace.pair g.val h.val ((σ:ℂ)+I*(t:ℂ))=
      AllCuspMellinNormalization.angularPair g h σ t := by
  have he : 2*Real.pi*(t/(2*Real.pi))=t := by field_simp
  have H := CompactReflectedLaplace.pair_line g.val h.val σ (t/(2*Real.pi))
  simpa only [he,AllCuspMellinNormalization.angularPair] using H

lemma kernel_line (i j : SingularCusp χ) (g h : Test) (σ t : ℝ) :
    kernel χ i j g h ((σ:ℂ)+I*(t:ℂ))=
      AllCuspMellinNormalization.angularPair g h σ t*
        AllCuspScatteringContinuation.continued χ j i ((σ:ℂ)+I*(t:ℂ)) := by
  rw [kernel,pair_angular]

lemma meromorphic_kernel (i j : SingularCusp χ) (g h : Test) : Meromorphic (kernel χ i j g h) := by
  intro s
  exact ((CompactReflectedLaplace.differentiable_pair g.property.1.continuous g.property.2
    h.property.1.continuous h.property.2).analyticAt s).meromorphicAt.mul
    (AllCuspScatteringContinuation.meromorphic_continued χ j i s)

end DirichletWeylBound.AllCuspMeromorphicPacket
