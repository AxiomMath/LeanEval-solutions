module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalClassicalTwistLSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussTwistLevel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalClassicalTwistConsumer
open Complex UpperHalfPlane OriginalCubicSpectralBasis CompactQuotientGreen
open scoped ContDiff
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The actual twist has trivial character on the explicitly valid level q². -/
lemma level (b : Basis χ) (i : b.ι) (g : CongruenceSubgroup.Gamma0 (q*q)) (z : ℍ) :
    OriginalGaussTwist.function χ (b.vector i) (b.lam i) (b.he i) (g•z)=
      OriginalGaussTwist.function χ (b.vector i) (b.lam i) (b.he i) z :=
  GaussTwistLevel.invariant χ _
    (FrickeSmoothRepresentative.automorphic χ (b.vector i) (b.lam i) (b.he i) (b.e i).property) g z

/-- A nonzero actual classical twist, with the proved eigenvalue, level, signed coefficients and parity. -/
lemma realization (hχ : χ.IsPrimitive) (b : Basis χ) (i : b.ι)
    (hρ : OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1≠0) :
    ∃G : ℍ→ℂ,G=OriginalGaussTwist.function χ (b.vector i) (b.lam i) (b.he i) ∧
      G≠0 ∧ ContDiffOn ℝ ∞ (coord G) CompactPoincareSeries.upper ∧
      (∀z,Delta G z=(b.lam i:ℂ)*G z) ∧
      (∀g : CongruenceSubgroup.Gamma0 (q*q),∀z,G (g•z)=G z) ∧
      (∀n : ℤ,∀y : ℝ,0<y →SmoothInfinityCoefficient.coefficient G n y=
        χ (n:ZMod q)*OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) n*
          OriginalPoincareBessel.profile (Complex.sqrt (1/4-(b.lam i:ℂ))) n y) ∧
      (∀z,G (UpperHalfPlane.J•z)=(χ (-1)*(b.parity i:ℂ))*G z) := by
  refine ⟨_,rfl,OriginalClassicalGaussTwist.nonzero χ (b.vector i) (b.lam i) (b.he i)
    (b.e i).property hχ hρ,OriginalGaussTwist.smooth χ (b.vector i) (b.lam i) (b.he i),
    OriginalClassicalGaussTwist.eigen χ (b.vector i) (b.lam i) (b.he i),level b i,?_,?_⟩
  · intro n y hy
    exact OriginalClassicalGaussTwist.fourier χ (b.vector i) (b.lam i) (b.he i)
      (b.e i).property hχ n hy
  · exact OriginalGaussTwistSymmetry.parity χ (b.vector i) (b.lam i) (b.he i)
      (b.e i).property (b.parity i:ℂ) (b.reflection i)

/-- Genuine rapid decay of every horizontal jet at infinity; no all-cusp claim is hidden here. -/
lemma infinity_jets (b : Basis χ) (i : b.ι) (n : ℕ) :
    ∃C : ℝ,0<C ∧ ∀x y : ℝ,1≤y →
      ‖iteratedDeriv n (fun a : ℝ => OriginalGaussTwist.function χ (b.vector i) (b.lam i) (b.he i)
        (ofComplex (⟨a,y⟩:ℂ))) x‖≤C*Real.exp (-(Real.pi/4)*y) :=
  OriginalGaussTwist.jets χ (b.vector i) (b.lam i) (b.he i) (b.e i).property n

end DirichletWeylBound.OriginalClassicalTwistConsumer
