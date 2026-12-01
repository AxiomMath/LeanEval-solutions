module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeMomentSigns
public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortProducer
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedBroadBothSigns

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubeFreeShortMoment
open Complex NaturalShortProducer

/-- Exact SHORT producer using central signs only at cube-free levels. -/
theorem short_test
    (hs : CubeFreeMomentSigns.CentralNonnegative)
    (hR : SignedOffDiagonalBound) : NaturalMomentEndpoint.ShortTestBound := by
  intro η hη δ hδ
  obtain ⟨emax,hemax,hehalf,D,hD,hd⟩:=WeightedShortAFEDiagonalEndpoint.exists_uniform_width_bound η hη
  obtain ⟨e,he,hem,he2,E,hE,K,hK,hr⟩:=hR η hη δ hδ emax hemax
  refine ⟨e,he,he2,(4*Real.pi)*(D+E),by positivity,K,hK,?_⟩
  intro q hq inst χ hp hn T hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT1 : 1≤T := by have hqδ:=Real.one_le_rpow hq1 hδ.le; nlinarith
  have hT0 : 0<T:=zero_lt_one.trans_le hT1
  have hΔ : 1≤T^e:=Real.one_le_rpow hT1 he.le
  have hD2 : (T^e)^2≤T := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hT0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hT1 (show e*(2:ℝ)≤1 by linarith)).trans_eq (Real.rpow_one T)
  obtain ⟨hsum,hdiag⟩:=hd e he hem q χ T hT1
  have hgeom:=geometry_residual_le χ T (T^e) hΔ hD2 (D*(q:ℝ)^η*T^(1+η))
    (E*(q:ℝ)^η*T^(1+η)) ((norm_tsum_le_tsum_norm hsum).trans hdiag) (hr q hq χ hp hn T hT hΔ hD2)
  obtain ⟨B⟩:=OriginalCubicSpectralBasis.nonempty χ hp
  obtain ⟨hi,hm⟩:=NaturalShortReduction.tested_bound χ T (T^e) hΔ hD2 hp hn B (hs q hq χ hp B)
    (D*(q:ℝ)^η*T^(1+η)+E*(q:ℝ)^η*T^(1+η)) (by positivity) hgeom
  refine ⟨hi,hm.trans_eq ?_⟩
  ring

/-- Both proved broad-family bounds require residual signs only at cube-free levels. -/
theorem broad_of_prime_and_signs {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (hr : CubeFreeMomentSigns.ShortResidualNonnegative) : NaturalShortBroadReduction.Bound 182 := by
  intro η hη γ hγ cap hcap
  obtain ⟨δmax,hmax,hhalf,hb⟩ := SelectedBroadBothSigns.exists_bound hA hprime η γ hη hγ 182 le_rfl
  let δ := min cap δmax
  have hδ : 0<δ := lt_min hcap hmax
  have hδmax : δ≤δmax := min_le_right _ _
  obtain ⟨C,hC,hc⟩ := hb δ hδ hδmax
  refine ⟨δ,hδ,min_le_left _ _,hδmax.trans hhalf,(4/Real.pi)*C,by positivity,
    64*Real.pi,by nlinarith [Real.pi_gt_three],?_⟩
  intro q hq iq χ hχ hn T hT hΔ hDT
  have hh := NaturalShortBroadNorm.value_le χ T (T^δ) hΔ hDT 182 (C*(q:ℝ)^η*T^(1+η))
    (hc q hq χ hχ T hT)
  have hs := hr q hq χ hχ hn T (T^δ) hΔ hDT
  nlinarith

end DirichletWeylBound.CubeFreeShortMoment
