module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPartialGaussianPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinGCDCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryThetaPartialPoisson
open Classical Complex UpperHalfPlane BinaryGaussianCoordinates MultidimensionalPoisson
variable (q : ℕ) [NeZero q]

/-- The unchanged finite binary coefficient in the original (c,d) row convention. -/
def coefficient (A : (Fin 2→Fin q)→ℂ) (c d : ZMod q) : ℂ :=
  BinaryEpsteinGCDCoefficient.ringCoefficient q A ![d,c]

/-- The genuine full theta series split into its complete horizontal integer rows. -/
lemma theta_rows (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 0<t) :
    BinaryPeriodicTheta.theta q A z t=
      ∑'c : ℤ,BinaryPartialGaussianPoisson.row q (coefficient q A) c z.re z.im t := by
  let e : (Fin 2→ℤ)≃ℤ × ℤ := (finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)
  let F : (Fin 2→ℤ)→ℂ := fun n=>A (residues 2 q n)*
    Complex.exp (-((Real.pi*t:ℝ):ℂ)*(quadratic z (latticePoint 2 1 n):ℂ))
  have hF : Summable F := BinaryPeriodicTheta.summable_theta q A z ht
  have hs0 : Summable (F ∘ e.symm) := e.symm.summable_iff.mpr hF
  have hs : Summable (fun p : ℤ × ℤ=>F (e.symm p)) := hs0
  change (∑'n : Fin 2→ℤ,F n)=_
  rw [←e.symm.tsum_eq F,hs.tsum_prod]
  apply tsum_congr
  intro c
  unfold BinaryPartialGaussianPoisson.row
  apply tsum_congr
  intro d
  simp only [F,e,Equiv.symm_trans_apply,Equiv.prodComm_symm,Equiv.prodComm_apply,
    Prod.swap_prod_mk,finTwoArrowEquiv_symm_apply]
  have ha := BinaryEpsteinGCDCoefficient.ringCoefficient_residues q A ![d,c]
  have he : (fun l : Fin 2=>(![d,c] l:ZMod q))= ![(d:ZMod q),(c:ZMod q)] := by
    funext l
    fin_cases l <;> rfl
  rw [he] at ha
  rw [←ha]
  change coefficient q A (c:ZMod q) (d:ZMod q)*_=coefficient q A (c:ZMod q) (d:ZMod q)*_
  congr 2
  simp only [quadratic,latticePoint,one_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  ring

/-- Actual partial Poisson expansion of the original full weighted theta series, keeping all
integer c and m, both signs, and the original negative finite DFT coefficient. -/
lemma theta_poisson (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {t : ℝ} (ht : 0<t) :
    BinaryPeriodicTheta.theta q A z t=
      ∑'c : ℤ,Complex.exp (-((Real.pi*t*z.im*(c:ℝ)^2:ℝ):ℂ))*(t/z.im:ℂ)^(-(1/2:ℂ))*
        ∑'m : ℤ,BoundaryPartialFourier.value q (coefficient q A) (c:ZMod q) (-(m:ZMod q))*
          Complex.exp (-(Real.pi:ℂ)/(t/z.im:ℂ)*((m:ℝ)/(q:ℝ):ℂ)^2)*
            Complex.exp (2*Real.pi*Complex.I*m*((c:ℝ)*z.re/(q:ℝ))) := by
  rw [theta_rows q A z ht]
  exact tsum_congr (fun c=>BinaryPartialGaussianPoisson.row_poisson q _ c z.re z.im_pos ht)

end DirichletWeylBound.BinaryThetaPartialPoisson
