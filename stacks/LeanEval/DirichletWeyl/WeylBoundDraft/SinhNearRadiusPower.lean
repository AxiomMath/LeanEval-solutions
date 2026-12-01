module
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.SinhNearRadiusPower
open Real

/-- A cubic finite-jet loss, its tenth Mellin seminorm and the true near radius cost only
thirty-three powers of a common small scale. -/
lemma bound {R L H D K B : ℝ} (hH : 1≤H) (hD : 0<D) (hK : 0≤K)
    (hR : 0≤R) (hL : 0≤L) (hRH : R≤H) (hLH : L≤D*H) (hB : 0≤B)
    (hBpoly : B≤K*(1+R+L)^3) :
    R*Real.sqrt ((8*L)^3)*B^10≤
      (Real.sqrt ((8*D)^3)*(K*(2+D)^3)^10)*H^33 := by
  have hH0 : 0≤H := by linarith
  have hs : 1+R+L≤(2+D)*H := by nlinarith
  have hcube : (8*L)^3≤(8*D)^3*(H^2)^2 := by
    calc
      _ ≤ (8*(D*H))^3 := by gcongr
      _ = (8*D)^3*H^3 := by ring
      _ ≤ (8*D)^3*H^4 := by gcongr; norm_num
      _ = _ := by ring
  have hroot : Real.sqrt ((8*L)^3)≤Real.sqrt ((8*D)^3)*H^2 := by
    apply (Real.sqrt_le_sqrt hcube).trans_eq
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq_eq_abs,abs_of_nonneg (sq_nonneg H)]
  have hpoly : B≤(K*(2+D)^3)*H^3 := by
    calc
      _ ≤ K*(1+R+L)^3 := hBpoly
      _ ≤ K*((2+D)*H)^3 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ H*(Real.sqrt ((8*D)^3)*H^2)*((K*(2+D)^3)*H^3)^10 := by gcongr
    _ = _ := by ring
end DirichletWeylBound.SinhNearRadiusPower
