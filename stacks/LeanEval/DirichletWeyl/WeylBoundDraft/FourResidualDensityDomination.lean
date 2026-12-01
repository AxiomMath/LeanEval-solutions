module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourSelectedAtomPairs
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFourSingleGroup
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidualDomination
public import LeanEval.DirichletWeyl.WeylBoundDraft.OddQuadraticDensityDomination

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourResidualDensityDomination
open Complex FourBoundaryAtomFamily AllCuspFourAtomDensity
variable {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m) (hm : m.IsCubeFree')
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
include h hm hχ

/-- The actual two distinguished groups dominate the correctly folded selected term. -/
theorem low (hsq : χ^2≠1) (T t : ℝ) (ht : 0<t) :
    ((2*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
      InfiniteWeightedAFESpectral.sixth T χ (-t))).re≤(AllCuspInfiniteAFEDensity.low χ T t).re := by
  let : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ) :=
    fun ψ=>oddFintype h χ ψ
  obtain ⟨A,B,hAB,hA,hB⟩ := FourSelectedAtomPairs.selected_low_pair hm h χ hχ hsq T t ht
  have H := AllCuspFourDensityExchange.low_two_groups_le h hm χ hχ T t A B hAB
  rw [← Complex.re_sum,← Complex.re_sum,hA,hB] at H
  have htwo (z : ℂ) : (2*z).re=2*z.re := by simp
  simp only [mul_assoc,htwo] at H
  have hpos := AllCuspResidualDomination.low_selected_nonneg χ T t
  have hneg := AllCuspResidualDomination.low_selected_nonneg χ T (-t)
  rw [mul_add,add_re]
  linarith

/-- The one actual transverse group suffices in the quadratic case, including m=1. -/
theorem low_quadratic (hsq : χ^2=1) (T t : ℝ) (ht : 0<t) :
    ((4*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
      InfiniteWeightedAFESpectral.sixth T χ (-t))).re≤(AllCuspInfiniteAFEDensity.low χ T t).re := by
  let : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ) :=
    fun ψ=>oddFintype h χ ψ
  obtain ⟨A,hA⟩ := FourSelectedAtomPairs.selected_low_singleton hm h χ hχ T t ht
  have H := AllCuspFourSingleGroup.low_one_group_le h hm χ hχ T t A
  rw [← Complex.re_sum,hA] at H
  have htwo (z : ℂ) : (2*z).re=2*z.re := by simp
  simp only [mul_assoc,htwo] at H
  have hpos := AllCuspResidualDomination.low_selected_nonneg χ T t
  rw [QuadraticSelectedDensityEven.low χ hsq,OddQuadraticDensityDomination.half_scalar]
  linarith

/-- The actual two distinguished groups dominate the correctly folded selected term. -/
theorem short (hsq : χ^2≠1) (T Δ t : ℝ) (ht : 0<t) :
    ((2*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
      InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))).re≤(AllCuspInfiniteAFEDensity.short χ T Δ t).re := by
  let : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ) :=
    fun ψ=>oddFintype h χ ψ
  obtain ⟨A,B,hAB,hA,hB⟩ := FourSelectedAtomPairs.selected_short_pair hm h χ hχ hsq T Δ t ht
  have H := AllCuspFourDensityExchange.short_two_groups_le h hm χ hχ T Δ t A B hAB
  rw [← Complex.re_sum,← Complex.re_sum,hA,hB] at H
  have htwo (z : ℂ) : (2*z).re=2*z.re := by simp
  simp only [mul_assoc,htwo] at H
  have hpos := AllCuspResidualDomination.short_selected_nonneg χ T Δ t
  have hneg := AllCuspResidualDomination.short_selected_nonneg χ T Δ (-t)
  rw [mul_add,add_re]
  linarith

/-- The one actual transverse group suffices in the quadratic case, including m=1. -/
theorem short_quadratic (hsq : χ^2=1) (T Δ t : ℝ) (ht : 0<t) :
    ((4*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
      InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))).re≤(AllCuspInfiniteAFEDensity.short χ T Δ t).re := by
  let : ∀ ψ : DirichletCharacter ℂ (4*m),Fintype (OddAtom h χ ψ) :=
    fun ψ=>oddFintype h χ ψ
  obtain ⟨A,hA⟩ := FourSelectedAtomPairs.selected_short_singleton hm h χ hχ T Δ t ht
  have H := AllCuspFourSingleGroup.short_one_group_le h hm χ hχ T Δ t A
  rw [← Complex.re_sum,hA] at H
  have htwo (z : ℂ) : (2*z).re=2*z.re := by simp
  simp only [mul_assoc,htwo] at H
  have hpos := AllCuspResidualDomination.short_selected_nonneg χ T Δ t
  rw [QuadraticSelectedDensityEven.short χ hsq,OddQuadraticDensityDomination.half_scalar]
  linarith

end DirichletWeylBound.FourResidualDensityDomination
