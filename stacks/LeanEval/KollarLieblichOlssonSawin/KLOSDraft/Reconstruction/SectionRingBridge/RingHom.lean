module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingBridge.Powers
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingGeom
public import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.SerreFiniteness

set_option maxSynthPendingDepth 3

/-!
# Bridge, part 3: the graded ring map from Stacks' section ring onto `R(D) = ⊕ L(mD) T^m`

Assembles `odFn` (Powers.lean) into a surjective ring homomorphism
`Stacks.GradedSections.sectionRing (OD D) →+* SectionRing κ D`, w.r.t. the commutative ring
structure `Stacks.SectionRingGeometric.schemeSectionCommRing` used by Stacks' finite-generation
theorem (Tag 0B5T).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField]

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
  Stacks.SectionRingGeometric.schemeSectionCommRing

open Stacks.GradedSections in
theorem odFn_mem_secFamily (hc : IsConstantField X κ) {D : Div X} (hD : D.IsLocPrincipal) (n : ℕ)
    (s : powSections (OD D) n) : odFn hD n s ∈ secFamily κ D n := by
  have : odFn hD n s ∈ Set.range (odFn hD n) := ⟨s, rfl⟩
  rw [odFn_range hc hD n] at this
  exact this

open Stacks.GradedSections in
theorem odFn_zero {D : Div X} (hD : D.IsLocPrincipal) (n : ℕ) : odFn hD n (0 : powSections (OD D) n) = 0 := by
  have h := odFn_add hD n 0 0
  rw [add_zero] at h
  simpa using h

open Stacks.GradedSections in
/-- The additive map in degree `n`. -/
def odSecAddHom (hc : IsConstantField X κ) {D : Div X} (hD : D.IsLocPrincipal) (n : ℕ) :
    powSections (OD D) n →+ SectionRing κ D where
  toFun s := secMonomial n (odFn hD n s) (odFn_mem_secFamily hc hD n s)
  map_zero' := by
    apply Subtype.ext
    simp [odFn_zero]
  map_add' s t := by
    apply Subtype.ext
    simp [odFn_add, map_add]

open Stacks.GradedSections MonoidalCategory in
theorem odFn_one (hc : IsConstantField X κ) {D : Div X} (hD : D.IsLocPrincipal) :
    odFn hD 0 (GradedMonoid.GOne.one : powSections (OD D) 0) = 1 := by
  have h1 : (1 : X.functionField) ∈ Set.range (odFn hD 0) := by
    rw [odFn_range hc hD 0]
    exact one_mem_L_zero_smul κ D
  obtain ⟨s, hs⟩ := h1
  have h := odFn_mul hD 0 0 s (GradedMonoid.GOne.one : powSections (OD D) 0)
  have e : mul s (GradedMonoid.GOne.one : powSections (OD D) 0) = s := by
    rw [mul_def, mulMap_zero]
    exact Category.id_comp s
  rw [e, hs, one_mul] at h
  exact h.symm

/-- The graded ring map `⨁_m Γ(𝒪(D)^{⊗ m}) → ⊕_m L(mD) T^m`, `s ↦ ∑ odFn s T^m`. -/
def odSecRingHom (hc : IsConstantField X κ) {D : Div X} (hD : D.IsLocPrincipal) :
    Stacks.GradedSections.sectionRing (OD D) →+* SectionRing κ D :=
  DirectSum.toSemiring (odSecAddHom hc hD)
    (by
      apply Subtype.ext
      simp [odSecAddHom, odFn_one hc hD])
    (by
      intro i j s t
      apply Subtype.ext
      simp [odSecAddHom, Stacks.GradedSections.gMul_def, odFn_mul,
      Polynomial.monomial_mul_monomial])

/-- On a homogeneous element of degree `m` the ring map is `odFn · T^m`. -/
theorem odSecRingHom_of (hc : IsConstantField X κ) {D : Div X} (hD : D.IsLocPrincipal) (m : ℕ)
    (s : Stacks.GradedSections.powSections (OD D) m) :
    ((odSecRingHom hc hD (DirectSum.of (Stacks.GradedSections.powSections (OD D)) m s) :
      SectionRing κ D) : Polynomial X.functionField) = Polynomial.monomial m (odFn hD m s) := by
  simp [odSecRingHom, odSecAddHom]

theorem odSecRingHom_surjective (hc : IsConstantField X κ) {D : Div X} (hD : D.IsLocPrincipal) :
    Function.Surjective (odSecRingHom hc hD) := by
  intro p
  have hp : p = ∑ n ∈ p.1.support, secMonomial n (p.1.coeff n) (p.2 n) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    simp only [coe_secMonomial]
    exact Polynomial.as_sum_support p.1
  rw [hp]
  refine ⟨∑ n ∈ p.1.support, DirectSum.of (Stacks.GradedSections.powSections (OD D)) n
    (Classical.choose ((odFn_range hc hD n).symm ▸ (p.2 n) : p.1.coeff n ∈ Set.range (odFn hD n))), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  apply Subtype.ext
  rw [odSecRingHom_of, coe_secMonomial]
  congr 1
  exact Classical.choose_spec ((odFn_range hc hD n).symm ▸ (p.2 n) : p.1.coeff n ∈ Set.range (odFn hD n))

/-- The degree-zero part of the Stacks section ring maps to the constants. -/
theorem odSecRingHom_zeroHom (hc : IsConstantField X κ) {D : Div X} (hD : D.IsLocPrincipal)
    (γ : Γ(X, ⊤)) :
    ∃ c : κ, ((odSecRingHom hc hD (Stacks.SectionRingZero.sectionRingZeroHom X (OD D) γ) :
      SectionRing κ D) : Polynomial X.functionField) =
        Polynomial.C (algebraMap κ X.functionField c) := by
  have hm := odFn_mem_secFamily hc hD 0 ((Stacks.SectionRingGeometric.unitScalarAddEquiv X).symm γ)
  rw [mem_secFamily, zero_smul, mem_L (X := X) κ hc] at hm
  have h2 : odFn hD 0 ((Stacks.SectionRingGeometric.unitScalarAddEquiv X).symm γ) ∈
      Set.range (algebraMap κ X.functionField) := by
    rw [← hc]
    rcases hm with h | h
    · exact Or.inr h
    · exact Or.inl (by simpa using h)
  obtain ⟨c, hc'⟩ := h2
  refine ⟨c, ?_⟩
  have h3 := odSecRingHom_of hc hD 0 ((Stacks.SectionRingGeometric.unitScalarAddEquiv X).symm γ)
  refine Eq.trans ?_ (h3.trans ?_)
  · rfl
  · rw [hc']; simp

end KLOS

end
