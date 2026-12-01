module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompositeBoundaryAtomMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.DistinguishedBoundaryChannelDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalDistinguishedAtoms
open Complex CompositeBoundaryAtomRows OddCompositeBoundaryAtoms CompositeBoundaryAtomMass
open BoundaryFixedScalarExpansion DistinguishedBoundaryChannelDensity

/-- Public density identity at the original modulus, with the original transverse function and mass. -/
lemma transverse_low {q : ℕ} [NeZero q] (hq : 1<q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (T t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ (χ^2) (transverseRow χ)
      (BoundaryFiniteNorm.squared (transverseRow χ)) T p t)=
      if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t else 0 := by
  have H [NeZero (1*q)] (χ' : DirichletCharacter ℂ (1*q)) (hp : χ'.IsPrimitive) :
      (∑' p,AllCuspAFEAtomDensity.lowTerm χ' (χ'^2) (transverseRow χ')
        ((q:ℝ)*Nat.totient (1*q)) T p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ' t else 0 := by
    have H' := transverse_low_selected (Nat.coprime_one_left q) hq χ' hp T t
    rw [←mixed_original _ hq,mixed_left_one,transverse_psi] at H'
    exact H'
  generalize hN : 1*q=N at H
  rw [Nat.one_mul] at hN
  subst N
  rw [transverse_mass]
  exact H χ hχ

lemma transverse_short {q : ℕ} [NeZero q] (hq : 1<q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (T Δ t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ (χ^2) (transverseRow χ)
      (BoundaryFiniteNorm.squared (transverseRow χ)) T Δ p t)=
      if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t else 0 := by
  have H [NeZero (1*q)] (χ' : DirichletCharacter ℂ (1*q)) (hp : χ'.IsPrimitive) :
      (∑' p,AllCuspAFEAtomDensity.shortTerm χ' (χ'^2) (transverseRow χ')
        ((q:ℝ)*Nat.totient (1*q)) T Δ p t)=
        if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ' t else 0 := by
    have H' := transverse_short_selected (Nat.coprime_one_left q) hq χ' hp T Δ t
    rw [←mixed_original _ hq,mixed_left_one,transverse_psi] at H'
    exact H'
  generalize hN : 1*q=N at H
  rw [Nat.one_mul] at hN
  subst N
  rw [transverse_mass]
  exact H χ hχ

lemma axis_low {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q≠1) (hsq : ((χ⁻¹)^2).IsPrimitive) (T t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ ((χ⁻¹)^2) (axisRow χ)
      (BoundaryFiniteNorm.squared (axisRow χ)) T p t)=
      if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  rw [axis_mass]
  exact pure_axis_low_selected χ hχ hq hsq T t

lemma axis_short {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q≠1) (hsq : ((χ⁻¹)^2).IsPrimitive) (T Δ t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ ((χ⁻¹)^2) (axisRow χ)
      (BoundaryFiniteNorm.squared (axisRow χ)) T Δ p t)=
      if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  rw [axis_mass]
  exact pure_axis_short_selected χ hχ hq hsq T Δ t

lemma mixed_low {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) (hχ : χ.IsPrimitive) (hq : a*b≠1)
    (ha : (χ^2).conductor=a) (T t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ ((χ⁻¹)^2) (mixedRow h χ)
      (BoundaryFiniteNorm.squared (mixedRow h χ)) T p t)=
      if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  rw [mixed_mass,mixed_original h hb]
  rw [←ConductorSelectedChannel.scalar_character h χ ha]
  exact conductor_low_selected h hb χ hχ hq ha T t

lemma mixed_short {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) (hχ : χ.IsPrimitive) (hq : a*b≠1)
    (ha : (χ^2).conductor=a) (T Δ t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ ((χ⁻¹)^2) (mixedRow h χ)
      (BoundaryFiniteNorm.squared (mixedRow h χ)) T Δ p t)=
      if 0<t then (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  rw [mixed_mass,mixed_original h hb]
  rw [←ConductorSelectedChannel.scalar_character h χ ha]
  exact conductor_short_selected h hb χ hχ hq ha T Δ t

end DirichletWeylBound.OriginalDistinguishedAtoms
