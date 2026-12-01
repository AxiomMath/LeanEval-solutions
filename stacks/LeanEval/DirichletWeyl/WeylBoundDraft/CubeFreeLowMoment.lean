module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeMomentSigns

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubeFreeLowMoment
open Complex CubeFreeMomentSigns

/-- Exact LOW producer using signs only at cube-free levels. -/
theorem low_test {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (hs : CentralNonnegative) (hr : LowResidualNonnegative) : NaturalMomentEndpoint.LowTestBound := by
  refine ⟨38,by norm_num,?_⟩
  intro η hη
  obtain ⟨Q,K,hQ,hK,hb⟩:=WeightedAFEOffDiagonalBound.exists_geometry_bound hA hprime hη
  refine ⟨max Q 2,(4*Real.pi)*K,by positivity,?_⟩
  intro q hq inst χ hp hn hlarge T hT hlow
  have hq2 : 2≤q := by exact_mod_cast (le_max_right Q 2).trans hlarge
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hTq : T≤(q:ℝ) := hlow.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (1/13:ℝ)≤1))
  obtain ⟨B⟩:=OriginalCubicSpectralBasis.nonempty χ hp
  have hg:=(Complex.re_le_norm _).trans (hb q hq2 hq ((le_max_left _ _).trans hlarge) χ hp T hT hTq)
  obtain ⟨hi,hm⟩:=NaturalLowReduction.tested_bound χ T (zero_lt_one.trans_le hT) hp hn B
    (hs q hq χ hp B) (hr q hq χ hp hn T (zero_lt_one.trans_le hT)) (K*(q:ℝ)^η*T^38) (by positivity) hg
  refine ⟨hi,hm.trans_eq ?_⟩
  rw [Real.rpow_ofNat]
  ring

end DirichletWeylBound.CubeFreeLowMoment
