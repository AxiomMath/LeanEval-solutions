module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspInverseCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringPole

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspConvergentAdjoint
open Complex AllCuspLogPackets AllCuspDoubleCosets AllCuspMellinSeries AllCuspInverseClasses
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma coefficient_sum_adjoint (i j : SingularCusp χ) (s : ℂ) :
    (∑' d : Classes χ j i,coefficient χ j i (conj s) d)=
      conj (∑' d : Classes χ i j,coefficient χ i j s d) := by
  calc
    _ = ∑' d : Classes χ i j,coefficient χ j i (conj s) (inverse χ i j d) :=
      ((inverse χ i j).tsum_eq _).symm
    _ = ∑' d : Classes χ i j,conj (coefficient χ i j s d) :=
      tsum_congr (AllCuspInverseCoefficient.coefficient_inverse χ i j s)
    _ = _ := (conj_tsum _).symm

/-- Actual absolutely convergent scattering adjoint, with both cusp widths and unitary nebentypus. -/
lemma scattering_adjoint (i j : SingularCusp χ) {s : ℂ} (_hs : 1<s.re) :
    scattering χ j i (conj s)=conj (scattering χ i j s) := by
  have he : conj s-1/2=conj (s-1/2) := by simp only [map_sub,map_div₀,map_one,map_ofNat]
  rw [scattering,scattering,coefficient_sum_adjoint,he,Gamma_conj,Gamma_conj]
  simp only [map_mul,map_div₀,Complex.conj_ofReal]

lemma continued_adjoint (i j : SingularCusp χ) {s : ℂ} (hs : 1<s.re) :
    AllCuspScatteringContinuation.continued χ j i (conj s)=
      conj (AllCuspScatteringContinuation.continued χ i j s) := by
  rw [AllCuspScatteringContinuation.continued_eq_scattering χ j i (by simpa using hs),
    AllCuspScatteringContinuation.continued_eq_scattering χ i j hs]
  exact scattering_adjoint χ i j hs

lemma completed_adjoint (i j : SingularCusp χ) {s : ℂ} (hs : 1<s.re) :
    AllCuspScatteringPole.completed χ j i (conj s)=conj (AllCuspScatteringPole.completed χ i j s) := by
  have hn : s≠1 := by intro he; simp [he] at hs
  have hcn : conj s≠1 := by
    intro he
    apply hn
    simpa only [conj_conj,map_one] using congrArg conj he
  rw [AllCuspScatteringPole.completed_eq χ j i hcn,AllCuspScatteringPole.completed_eq χ i j hn,
    continued_adjoint χ i j hs,map_mul,map_sub,map_one]

end DirichletWeylBound.AllCuspConvergentAdjoint
