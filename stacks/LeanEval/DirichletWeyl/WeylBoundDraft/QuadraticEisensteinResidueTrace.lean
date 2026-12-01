module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticEisensteinTrace
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinRegularizedContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticEisensteinResidueTrace
open Complex HyperbolicQuotient CongruenceSubgroup QuadraticEisensteinTrace
open EisensteinRegularizedContinuation EisensteinNonzeroContinuation EisensteinContinuation
open EisensteinCoefficientUniform
open scoped Topology

/-- The actual finite trace continues holomorphically through the genuine Eisenstein pole. -/
theorem regularized_trace {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
    {s : ℂ} (hs : 1/2<s.re) (z : UpperHalfPlane) :
    (∑' c : SL2 ⧸ Gamma0 q, regularizedE χ s ((c.out⁻¹ • z).re,(c.out⁻¹ • z).im))=
      regularizedE (1 : DirichletCharacter ℂ 1) s (z.re,z.im) := by
  let : Fintype (SL2 ⧸ Gamma0 q) := Fintype.ofFinite _
  simp only [tsum_fintype]
  have hsum : AnalyticOnNhd ℂ (fun u => ∑ c : SL2 ⧸ Gamma0 q,
      regularizedE χ u ((c.out⁻¹ • z).re,(c.out⁻¹ • z).im)) spectralDomain := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_spectralDomain
    intro u hu
    apply DifferentiableWithinAt.fun_sum
    intro c _
    exact ((analyticOnNhd_regularizedE χ (c.out⁻¹ • z).im_pos) u hu).differentiableAt.differentiableWithinAt
  have htwo : (2:ℂ)∈spectralDomain := by norm_num [spectralDomain]
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜:=ℂ) hsum
    (analyticOnNhd_regularizedE (1 : DirichletCharacter ℂ 1) z.im_pos)
    isPreconnected_spectralDomain htwo ?_ hs
  refine Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by norm_num : 1<(2:ℂ).re)) (fun u (hu : 1<u.re) => ?_)
  simp_rw [regularizedE_eq_eisenstein χ hu,regularizedE_eq_eisenstein (1 : DirichletCharacter ℂ 1) hu]
  rw [←Finset.mul_sum]
  congr 1
  simpa only [tsum_fintype] using eisenstein_trace χ hχ hu z

/-- The genuine residues obey the exact actual subgroup index, without any arithmetic index formula. -/
theorem residue_index {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) :
    ((Gamma0 q).index:ℂ)*(scatteringFactor χ 1/2)=
      scatteringFactor (1 : DirichletCharacter ℂ 1) 1/2 := by
  let : Fintype (SL2 ⧸ Gamma0 q) := Fintype.ofFinite _
  let z : UpperHalfPlane := ⟨I,by simp⟩
  have h := regularized_trace χ hχ (s:=1) (by norm_num) z
  simpa only [regularizedE_one,tsum_fintype,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Subgroup.index,Nat.card_eq_fintype_card] using h

end DirichletWeylBound.QuadraticEisensteinResidueTrace
