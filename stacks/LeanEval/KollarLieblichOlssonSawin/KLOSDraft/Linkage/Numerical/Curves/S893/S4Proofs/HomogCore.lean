module

public import StacksFrontier.AlgebraicGeometry.TensorPowerTrivialize.Power
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.FromAmple

set_option maxSynthPendingDepth 3

/-!
# S4 (4a, construction): the homogenisation `Σ cᵢ aⁱ b^{k+1-i}` of two sections of `L ^⊗ n`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open Stacks.SheafOfModules.TensorSheafification
open Stacks.TensorPowers (natTensorPow)
open Stacks.GradedSections (powSections mul)
open Stacks.SectionProduct (globalSection)
open Stacks.TensorPowerTrivialize

universe u

namespace KLOS.S893.Homog

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The homogeneous form `Σ_{i=0}^{k+1} cᵢ aⁱ b^{k+1-i}` of degree `k+1` in two sections of
`L ^⊗ n`, as a global section of `L ^⊗ (powDeg n k)`; defined by the Horner-type recursion
`F_{k+1} = c_{k+2} a^{k+2} + F_k · b`, with no degree transport. -/
noncomputable def homForm (c : ℕ → Γ(X, ⊤)) {n : ℕ} (a b : powSections L n) :
    (k : ℕ) → Γ(natTensorPow L (powDeg n k), ⊤)
  | 0 => c 1 • globalSection X _ a + c 0 • globalSection X _ b
  | k + 1 => c (k + 2) • globalSection X _ (sectionPow L a (k + 1)) +
      (show Γ(natTensorPow L (powDeg n (k + 1)), ⊤) from globalSection X _ (mul
        ((Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
          (natTensorPow L (powDeg n k))).symm (homForm c a b k)) b))

theorem resTop_add' {M : X.Modules} (x y : Γ(M, ⊤)) (V : X.Opens) :
    resTop M (x + y) V = resTop M x V + resTop M y V := map_add _ x y

theorem resTop_smul' {M : X.Modules} (r : Γ(X, ⊤)) (x : Γ(M, ⊤)) (V : X.Opens) :
    resTop M (r • x) V = X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r • resTop M x V :=
  Scheme.Modules.map_smul M (homOfLE (le_top : V ≤ ⊤)) r x

/-- The restriction of the homogeneous form to `V ≤ X_b`, where `a = f b`. -/
theorem resTop_homForm (c : ℕ → Γ(X, ⊤)) {n : ℕ} (a b : powSections L n) {V : X.Opens} (f : Γ(X, V))
    (hf : resTop (natTensorPow L n) (globalSection X _ a) V
            = f • resTop (natTensorPow L n) (globalSection X _ b) V) (k : ℕ) :
    resTop (natTensorPow L (powDeg n k)) (homForm L c a b k) V =
      (∑ i ∈ Finset.range (k + 2), X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (c i) * f ^ i) •
        resTop (natTensorPow L (powDeg n k)) (globalSection X _ (sectionPow L b k)) V := by
  induction k with
  | zero =>
      show resTop (natTensorPow L n) (c 1 • globalSection X _ a + c 0 • globalSection X _ b) V =
        (∑ i ∈ Finset.range 2, X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (c i) * f ^ i) •
          resTop (natTensorPow L n) (globalSection X _ b) V
      rw [resTop_add', resTop_smul', resTop_smul', hf, smul_smul]
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
        pow_one, add_smul]
      rw [add_comm]
  | succ k ih =>
      set e := Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
        (natTensorPow L (powDeg n k)) with he
      set x : powSections L (powDeg n k) := e.symm (homForm L c a b k) with hx
      have hGx : globalSection X _ x = homForm L c a b k := e.apply_symm_apply _
      have hA := resTop_sectionPow L b a f hf (k + 1)
      have hB : resTop (natTensorPow L (powDeg n k + n)) (globalSection X _ (mul x b)) V =
          (∑ i ∈ Finset.range (k + 2),
            X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (c i) * f ^ i) •
            resTop (natTensorPow L (powDeg n k + n))
              (globalSection X _ (mul (sectionPow L b k) b)) V := by
        rw [← Stacks.GradedSections.mul_comm' b x,
          ← Stacks.GradedSections.mul_comm' b (sectionPow L b k),
          resTop_globalSection_comp, resTop_globalSection_comp,
          resTop_globalSection_mul, resTop_globalSection_mul, hGx, ih,
          Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
      show resTop (natTensorPow L (powDeg n (k + 1)))
        (c (k + 2) • globalSection X _ (sectionPow L a (k + 1)) +
          (show Γ(natTensorPow L (powDeg n (k + 1)), ⊤) from globalSection X _ (mul x b))) V = _
      rw [resTop_add', resTop_smul', hA]
      have hB' : resTop (natTensorPow L (powDeg n (k + 1)))
          (globalSection X _ (mul x b)) V =
          (∑ i ∈ Finset.range (k + 2),
            X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (c i) * f ^ i) •
            resTop (natTensorPow L (powDeg n (k + 1)))
              (globalSection X _ (sectionPow L b (k + 1))) V := hB
      have hs : ∑ i ∈ Finset.range (k + 1 + 2),
            X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (c i) * f ^ i =
          ∑ i ∈ Finset.range (k + 2),
            X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (c i) * f ^ i +
          X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (c (k + 2)) * f ^ (k + 2) :=
        Finset.sum_range_succ _ _
      rw [hB', hs, add_smul, smul_smul]
      exact add_comm _ _

theorem mem_nv_add_of_notMem {M : X.Modules} {u w : Γ(M, ⊤)} {x : X}
    (hu : x ∈ Stacks.Ample.nonvanishingLocus M u) (hw : x ∉ Stacks.Ample.nonvanishingLocus M w) :
    x ∈ Stacks.Ample.nonvanishingLocus M (u + w) := by
  by_contra h
  have h1 := Stacks.Ample.nonvanishingLocus_add_subset M (u + w) (-w)
  rw [Stacks.Ample.nonvanishingLocus_neg, show u + w + -w = u by abel] at h1
  rcases h1 hu with h2 | h2
  · exact h h2
  · exact hw h2

/-- The homogeneous form does not vanish at a point where `a` does not, `b` does, and the leading
coefficient is a unit. -/
theorem mem_nv_homForm (c : ℕ → Γ(X, ⊤)) {n : ℕ} (a b : powSections L n) (k : ℕ) {x : X}
    (hxa : x ∈ Stacks.Ample.nonvanishingLocus (natTensorPow L n) (globalSection X _ a))
    (hxb : x ∉ Stacks.Ample.nonvanishingLocus (natTensorPow L n) (globalSection X _ b))
    (hc : IsUnit ((X.presheaf.Γgerm x).hom (c (k + 1)))) :
    x ∈ Stacks.Ample.nonvanishingLocus (natTensorPow L (powDeg n k)) (homForm L c a b k) := by
  cases k with
  | zero =>
      show x ∈ Stacks.Ample.nonvanishingLocus (natTensorPow L n)
        (c 1 • globalSection X _ a + c 0 • globalSection X _ b)
      refine mem_nv_add_of_notMem ?_ ?_
      · rw [Stacks.Ample.nonvanishingLocus_smul]
        exact ⟨(X.mem_basicOpen_top (c 1) x).2 hc, hxa⟩
      · intro h
        exact hxb (Stacks.Ample.nonvanishingLocus_smul_subset _ _ _ h)
  | succ k =>
      show x ∈ Stacks.Ample.nonvanishingLocus (natTensorPow L (powDeg n (k + 1)))
        (c (k + 2) • globalSection X _ (sectionPow L a (k + 1)) +
          (show Γ(natTensorPow L (powDeg n (k + 1)), ⊤) from globalSection X _ (mul
            ((Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
              (natTensorPow L (powDeg n k))).symm (homForm L c a b k)) b)))
      refine mem_nv_add_of_notMem ?_ ?_
      · rw [Stacks.Ample.nonvanishingLocus_smul]
        refine ⟨(X.mem_basicOpen_top (c (k + 2)) x).2 hc, ?_⟩
        rw [nonvanishingLocus_sectionPow]
        exact hxa
      · intro h
        have h2 := Stacks.SectionProduct.nonvanishingLocus_mul L (powDeg n k) n
          ((Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
              (natTensorPow L (powDeg n k))).symm (homForm L c a b k)) b
        have h3 : x ∈ Stacks.Ample.nonvanishingLocus (natTensorPow L (powDeg n k + n))
            (globalSection X _ (mul ((Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X
              (natTensorPow L (powDeg n k))).symm (homForm L c a b k)) b)) := h
        rw [h2] at h3
        exact hxb h3.2

end KLOS.S893.Homog

end
