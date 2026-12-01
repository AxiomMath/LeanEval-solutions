module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourDistinguishedAtomIndices
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticSelectedDensityEven

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourTransverseRowDensity
open Complex CompositeBoundaryAtomRows FourDistinguishedAtomIndices

/-- Original transverse grouped density, including m=1 and quadratic characters. -/
lemma low {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (T t : ℝ) :
    FourSelectedRowDensity.low h χ ((oddCharacter h χ)^2)
      (transverseRow (oddCharacter h χ)) T t=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t else 0 := by
  by_cases hm : m=1
  · subst m
    have he : oddCharacter h χ=1 := Subsingleton.elim _ _
    have hsq : χ^2=1 := by
      rw [←FourSelectedChannelNormalization.square h χ]
      change FourInducingLift.lift ((oddCharacter h χ)^2)=1
      rw [he,one_pow]
      exact map_one _
    have hp : (((oddCharacter h χ)⁻¹)^2).IsPrimitive := by
      rw [he,inv_one,one_pow]
      exact DirichletCharacter.isPrimitive_one_level_one
    have H := FourSelectedRowDensity.axis_low h χ hχ hp T t
    change FourSelectedRowDensity.low h χ (((oddCharacter h χ)⁻¹)^2)
      (axisRow (oddCharacter h χ)) T t=_ at H
    rw [he,inv_one,one_pow,axis_one,QuadraticSelectedDensityEven.low χ hsq] at H
    simpa only [he,one_pow,transverse_one] using H
  · have hm1 : 1<m := by have := NeZero.pos m;omega
    exact FourSelectedRowDensity.transverse_low hm1 h χ hχ T t

/-- Original transverse grouped density, including m=1 and quadratic characters. -/
lemma short {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (T Δ t : ℝ) :
    FourSelectedRowDensity.short h χ ((oddCharacter h χ)^2)
      (transverseRow (oddCharacter h χ)) T Δ t=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t else 0 := by
  by_cases hm : m=1
  · subst m
    have he : oddCharacter h χ=1 := Subsingleton.elim _ _
    have hsq : χ^2=1 := by
      rw [←FourSelectedChannelNormalization.square h χ]
      change FourInducingLift.lift ((oddCharacter h χ)^2)=1
      rw [he,one_pow]
      exact map_one _
    have hp : (((oddCharacter h χ)⁻¹)^2).IsPrimitive := by
      rw [he,inv_one,one_pow]
      exact DirichletCharacter.isPrimitive_one_level_one
    have H := FourSelectedRowDensity.axis_short h χ hχ hp T Δ t
    change FourSelectedRowDensity.short h χ (((oddCharacter h χ)⁻¹)^2)
      (axisRow (oddCharacter h χ)) T Δ t=_ at H
    rw [he,inv_one,one_pow,axis_one,QuadraticSelectedDensityEven.short χ hsq] at H
    simpa only [he,one_pow,transverse_one] using H
  · have hm1 : 1<m := by have := NeZero.pos m;omega
    exact FourSelectedRowDensity.transverse_short hm1 h χ hχ T Δ t

end DirichletWeylBound.FourTransverseRowDensity
