module
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEInterpolationPowers
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.AdmissibleShortInterpolation

/-- Coarse fourth-order interpolation preserves Delta and all AFE decay without stationary input. -/
lemma identity {A B D T H R E : ℝ} (hA : 0<A) (hB : 0<B) (hD : 0<D) (hT : 0<T)
    (hH : 0<H) (hR : 0<R) (hE : 0<E) :
    (A*H*D*R*T^2*E)^(1/4:ℝ)*(B*H*D*R^9*T^6*E)^(3/4:ℝ)=
      (A^(1/4:ℝ)*B^(3/4:ℝ))*H*D*R^7*T^5*E := by
  have h := AFEInterpolationPowers.identity (k:=4) (by norm_num) (mul_pos hA hE)
    (mul_pos hB hE) hD hT hH hR (mul_pos hR hT).le (show (0:ℝ)≤1 by norm_num)
  norm_num only [Nat.cast_ofNat,show (1-3/(4:ℝ))=1/4 by norm_num,
    show (4+3/(4:ℝ))=19/4 by norm_num,show (6+3/(4:ℝ))=27/4 by norm_num,
    show 2*4+1=9 by norm_num,show 4+2=6 by norm_num,Real.one_rpow,mul_one] at h
  have hE' : E^(1/4:ℝ)*E^(3/4:ℝ)=E := by rw [←Real.rpow_add hE];norm_num
  have hR' : R^(27/4:ℝ)*R^(1/4:ℝ)=R^7 := by rw [←Real.rpow_add hR];norm_num
  have hT' : T^(19/4:ℝ)*T^(1/4:ℝ)=T^5 := by rw [←Real.rpow_add hT];norm_num
  calc
    _ = ((A*E)*D*T*H*(R*T))^(1/4:ℝ)*((B*E)*D*H*R^9*T^6)^(3/4:ℝ) := by congr 2 <;> ring
    _ = _ := h
    _ = (A^(1/4:ℝ)*B^(3/4:ℝ))*H*D*(R^(27/4:ℝ)*R^(1/4:ℝ))*(T^(19/4:ℝ)*T^(1/4:ℝ))*(E^(1/4:ℝ)*E^(3/4:ℝ)) := by
      rw [Real.mul_rpow hA.le hE.le,Real.mul_rpow hB.le hE.le,Real.mul_rpow hR.le hT.le]
      ring
    _ = _ := by rw [hE',hR',hT']

end DirichletWeylBound.AdmissibleShortInterpolation
