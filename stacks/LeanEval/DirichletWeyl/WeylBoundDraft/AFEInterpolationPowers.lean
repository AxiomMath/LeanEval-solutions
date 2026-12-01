module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AFEInterpolationPowers

lemma identity {A B D T H R S E : ℝ} {k : ℕ} (hk : 3<k)
    (hA : 0<A) (hB : 0<B) (hD : 0<D) (hT : 0<T) (hH : 0<H) (hR : 0<R) (hS : 0≤S) (hE : 0≤E) :
    (A*D*T*H*S)^(1-3/(k:ℝ))*(B*D*H*R^(2*k+1)*T^(k+2)*E)^(3/(k:ℝ))=
      (A^(1-3/(k:ℝ))*B^(3/(k:ℝ)))*H*D*T^(4+3/(k:ℝ))*
        R^(6+3/(k:ℝ))*S^(1-3/(k:ℝ))*E^(3/(k:ℝ)) := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have heH : H^(1-3/(k:ℝ))*H^(3/(k:ℝ))=H := by
    rw [←Real.rpow_add hH,sub_add_cancel,Real.rpow_one]
  have heD : D^(1-3/(k:ℝ))*D^(3/(k:ℝ))=D := by
    rw [←Real.rpow_add hD,sub_add_cancel,Real.rpow_one]
  have heT : T^(1-3/(k:ℝ))*T^(((k+2:ℕ):ℝ)*(3/(k:ℝ)))=T^(4+3/(k:ℝ)) := by
    rw [←Real.rpow_add hT]
    congr 1
    push_cast
    field_simp
    ring
  have heR : (R^(2*k+1))^(3/(k:ℝ))=R^(6+3/(k:ℝ)) := by
    rw [←Real.rpow_natCast R,←Real.rpow_mul hR.le]
    congr 1
    push_cast
    field_simp
    ring
  rw [Real.mul_rpow (by positivity) hS,
    Real.mul_rpow (by positivity) hH.le,Real.mul_rpow (by positivity) hT.le,
    Real.mul_rpow hA.le hD.le,
    Real.mul_rpow (by positivity) hE,
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hH.le,Real.mul_rpow hB.le hD.le,heR,
    ←Real.rpow_natCast T,←Real.rpow_mul hT.le]
  calc
    _ = (A^(1-3/(k:ℝ))*B^(3/(k:ℝ)))*(H^(1-3/(k:ℝ))*H^(3/(k:ℝ)))*(D^(1-3/(k:ℝ))*D^(3/(k:ℝ)))*
        (T^(1-3/(k:ℝ))*T^(((k+2:ℕ):ℝ)*(3/(k:ℝ))))*R^(6+3/(k:ℝ))*S^(1-3/(k:ℝ))*E^(3/(k:ℝ)) := by ring
    _ = _ := by rw [heH,heT,heD]

end DirichletWeylBound.AFEInterpolationPowers
