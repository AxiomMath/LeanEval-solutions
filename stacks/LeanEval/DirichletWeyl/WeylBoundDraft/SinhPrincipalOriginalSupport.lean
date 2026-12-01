module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellSupportLower

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhPrincipalOriginalSupport
open Real ProductMellin GaussianTransverseChart

/-- Original retained support gives the genuine large Tr and Uphase scales and
retains the quantitative lower radius bound used for conductor savings. -/
lemma bounds {D K T X r R u U : ℝ}{a : Fin 3→ℝ}{z : Space 4}
    (hD : 1≤D)(hK : 1≤K)(hR : 8192*D+64*D*K≤R)
    (hX : 0<X)(hr : 0<r)(hXT : X≤16*T)(he : Real.exp u=X*r)
    (hU : U=Real.exp u*(a 0*a 1*a 2))
    (hz : Real.exp (z 3)≤D ∧ CubicPhaseMellin.ratio (expPoint z)≤D)
    (ha : scaled a z∈AdmissibleShortSinhShellSupport.parameterBox)
    (hh : R/2≤Real.exp (u+z 3)) : 2*K≤T*r ∧ 1≤U ∧ R≤32*D*(T*r) := by
  have hD0 : 0<D := lt_of_lt_of_le zero_lt_one hD
  have hK0 : 0<K := lt_of_lt_of_le zero_lt_one hK
  have hlarge : 8192*D≤R := by nlinarith only [hR,mul_pos hD0 hK0]
  have hs := SinhShellScaleSupport.scales_of_support hD hlarge hX hr hXT he hU hz ha hh
  have hl := SinhShellSupportLower.height hX hr hXT he hz.1 hh
  refine ⟨?_,hs.2,hl⟩
  have hm : (32*D)*(2*K)≤(32*D)*(T*r) := by nlinarith only [hR,hl,hD0]
  exact (mul_le_mul_iff_right₀ (show 0<32*D by positivity)).mp hm

end DirichletWeylBound.SinhPrincipalOriginalSupport
