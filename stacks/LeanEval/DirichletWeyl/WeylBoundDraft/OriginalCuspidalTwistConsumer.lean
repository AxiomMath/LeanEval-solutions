module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalClassicalTwistConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistCuspidal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspidalTwistConsumer
open Complex UpperHalfPlane OriginalCubicSpectralBasis CompactQuotientGreen MeasureTheory
open scoped ContDiff
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma realization (hχ : χ.IsPrimitive) (b : Basis χ) (i : b.ι)
    (hρ : OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1≠0) :
    ∃G : ℍ→ℂ,G=OriginalGaussTwist.function χ (b.vector i) (b.lam i) (b.he i) ∧
      G≠0 ∧ ContDiffOn ℝ ∞ (coord G) CompactPoincareSeries.upper ∧
      (∀z,Delta G z=(b.lam i:ℂ)*G z) ∧
      (∀g : CongruenceSubgroup.Gamma0 (q*q),∀z,G (g•z)=G z) ∧
      (∀n : ℤ,∀y : ℝ,0<y →SmoothInfinityCoefficient.coefficient G n y=
        χ (n:ZMod q)*OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) n*
          OriginalPoincareBessel.profile (Complex.sqrt (1/4-(b.lam i:ℂ))) n y) ∧
      (∀z,G (UpperHalfPlane.J•z)=(χ (-1)*(b.parity i:ℂ))*G z) ∧
      MemLp G 2 (volume.restrict (HyperbolicQuotient.gamma0Domain (q*q))) ∧
      (∀σ : KloostermanCosets.SL2,∀y : ℝ,0<y →
        (∫x in Set.Ico (0:ℝ) 1,CuspTailEnergy.slice (q:=q*q) G σ y x)=0) := by
  obtain ⟨G,hG,hne,hs,he,hl,hf,hp⟩ := OriginalClassicalTwistConsumer.realization hχ b i hρ
  refine ⟨G,hG,hne,hs,he,hl,hf,hp,?_,?_⟩
  · rw [hG]
    exact ClassicalTwistL2.actual χ (b.vector i) (b.lam i) (b.he i) (b.e i).property
  · rw [hG]
    intro σ y hy
    exact ClassicalTwistCuspidal.all_cusp_mean χ (b.vector i) (b.lam i) (b.he i) (b.e i).property σ hy

end DirichletWeylBound.OriginalCuspidalTwistConsumer
