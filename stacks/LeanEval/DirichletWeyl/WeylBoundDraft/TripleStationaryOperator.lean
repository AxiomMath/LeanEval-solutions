module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryRemainder

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set LineDeriv
open scoped FourierTransform RealInnerProductSpace
namespace DirichletWeylBound.TripleStationaryOperator
open TriplePhaseStationaryGaussian TriplePhaseStationaryMap

abbrev direction (i : Fin 3) : Vector := EuclideanSpace.single i 1

def second (i : Fin 3) (H : SchwartzMap Vector ℂ) : SchwartzMap Vector ℂ := ∂_{direction i} (∂_{direction i} H)
def operator (s : ℝ) (H : SchwartzMap Vector ℂ) : SchwartzMap Vector ℂ :=
  (s : ℂ) • (-second 0 H+second 1 H-second 2 H)
def iterate (s : ℝ) (j : ℕ) (H : SchwartzMap Vector ℂ) : SchwartzMap Vector ℂ := (operator s)^[j] H

def coefficient (X : ℝ) (j : ℕ) : ℂ := (I/(8*(Real.pi : ℂ)*(X : ℂ)))^j/(j.factorial : ℂ)
def expansion (N : ℕ) (s X : ℝ) (H : SchwartzMap Vector ℂ) : SchwartzMap Vector ℂ :=
  ∑ j ∈ Finset.range N, coefficient X j • iterate s j H

lemma second_apply (i : Fin 3) (H : SchwartzMap Vector ℂ) (u : Vector) :
    second i H u=iteratedFDeriv ℝ 2 H u (fun _ => direction i) := by
  exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv (m := fun _ : Fin 2 => direction i) (f := H) (x := u)

lemma fourier_direction (i : Fin 3) (H : SchwartzMap Vector ℂ) (ξ : Vector) :
    (𝓕 (∂_{direction i} H) : SchwartzMap Vector ℂ) ξ=(2*Real.pi*I)*(ξ i : ℂ)*(𝓕 H) ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have ht : (fun v : Vector => inner ℝ v (direction i)).HasTemperateGrowth := ((innerSL ℝ).flip (direction i)).hasTemperateGrowth
  rw [smul_apply,SchwartzMap.smulLeftCLM_apply_apply ht]
  simp [direction,EuclideanSpace.inner_single_right,smul_eq_mul,mul_assoc]

lemma fourier_second (i : Fin 3) (H : SchwartzMap Vector ℂ) (ξ : Vector) :
    (𝓕 (second i H) : SchwartzMap Vector ℂ) ξ=(-4*(Real.pi : ℂ)^2)*(ξ i : ℂ)^2*(𝓕 H) ξ := by
  unfold second
  rw [fourier_direction,fourier_direction]
  ring_nf
  simp [I_sq]

lemma fourier_operator (s : ℝ) (H : SchwartzMap Vector ℂ) (ξ : Vector) :
    (𝓕 (operator s H) : SchwartzMap Vector ℂ) ξ=(-4*(Real.pi : ℂ)^2)*(quadratic s ξ : ℂ)*(𝓕 H) ξ := by
  simp only [operator,sub_eq_add_neg,FourierTransform.fourier_smul,FourierTransform.fourier_add,
    FourierTransform.fourier_neg,smul_apply,add_apply,neg_apply,smul_eq_mul]
  rw [fourier_second,fourier_second,fourier_second]
  unfold quadratic
  push_cast
  ring

lemma fourier_iterate (s : ℝ) (j : ℕ) (H : SchwartzMap Vector ℂ) (ξ : Vector) :
    (𝓕 (iterate s j H) : SchwartzMap Vector ℂ) ξ=
      ((-4*(Real.pi : ℂ)^2)*(quadratic s ξ : ℂ))^j*(𝓕 H) ξ := by
  induction j with
  | zero => simp [iterate]
  | succ j ih =>
    have he : iterate s (j+1) H=operator s (iterate s j H) := Function.iterate_succ_apply' _ _ _
    rw [he,fourier_operator,ih,pow_succ]
    ring

end DirichletWeylBound.TripleStationaryOperator
