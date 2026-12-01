module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Ample

set_option maxSynthPendingDepth 3

/-!
# `X ≅ Proj R(D)` for an ample divisor (KLOS EF-15, Stacks 01Q1/01Q3)

For `X` normal projective integral and `D` ample, `X ≅ Proj (⊕_m L(mD) T^m)`, the isomorphism
matching `D₊(f T^m)` with `X ∖ supp (div f + m D)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable (κ : Type u) [Field κ] [Algebra κ X.functionField] (D : Div X)

/-- X ≅ Proj of the section ring, matching basic opens with complements of supports. -/
theorem exists_iso_proj (hX : GoodVariety X κ) (hD : IsBasisAmple X D) :
    ∃ φ : X ≅ Proj (secGrade (secFamily κ D)),
      ∀ (m : ℕ) (f : L κ (m • D)), f ≠ 0 →
        ((φ.hom ⁻¹ᵁ Proj.basicOpen (secGrade (secFamily κ D))
          (secMonomial m (f : X.functionField) f.2) : (X.Opens)) : Set X) =
          (divisorOf (f : X.functionField) + m • D).suppᶜ := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  obtain ⟨K, _, _, f, hf⟩ := hX.projective
  haveI : IsProper f := isProper_of_isProjectiveHom hf
  haveI : CompactSpace X := compactSpace_of_isProjectiveHom hf
  have hκ := hX.const
  refine ⟨isoProj hκ hD f, fun m g hg => ?_⟩
  have hg0 : (g : X.functionField) ≠ 0 := fun h => hg (Subtype.ext h)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hmem : (g : X.functionField) ∈ L κ ((0 : ℕ) • D) := g.2
    obtain ⟨c, hc⟩ : ∃ c : κ, algebraMap κ X.functionField c = g := by
      rw [mem_L κ hκ] at hmem
      rcases hmem with h | h
      · exact absurd h hg0
      · exact (hκ _).1 (Or.inl (by simpa using h))
    have hc0 : c ≠ 0 := fun h => hg0 (by rw [← hc, h, map_zero])
    have hdiv : divisorOf (g : X.functionField) + (0 : ℕ) • D = 0 := by
      funext y
      rw [← hc]
      simp [divisorOf, ord_algebraMap_eq_zero κ hκ hc0]
    have hinv : algebraMap κ X.functionField c⁻¹ ∈ secFamily κ D 0 := by
      have : algebraMap κ X.functionField c⁻¹ = c⁻¹ • (1 : X.functionField) := by
        rw [Algebra.smul_def, mul_one]
      show _ ∈ L κ ((0 : ℕ) • D)
      rw [this]
      exact (L κ ((0 : ℕ) • D)).smul_mem _ (one_mem_L_zero_smul κ D)
    ext x
    rw [hdiv]
    have hsupp : (0 : Div X).supp = ∅ := by simp [Div.supp]
    rw [hsupp, Set.compl_empty]
    refine iff_of_true ?_ trivial
    show (secMonomial 0 (g : X.functionField) g.2) ∉
      (((isoProj hκ hD f).hom x : AlgebraicGeometry.Proj (secGrade (secFamily κ D))).asHomogeneousIdeal)
    intro hmem'
    have h1 : (1 : SectionRing κ D) = secMonomial 0 (g : X.functionField) g.2 *
        secMonomial 0 (algebraMap κ X.functionField c⁻¹) hinv := by
      refine Eq.symm ((secMonomial_mul (V := secFamily κ D) 0 0 _ _ _ _).trans ?_)
      apply Subtype.ext
      have hne : algebraMap κ X.functionField c ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap κ X.functionField).injective).2 hc0
      simp [secMonomial, ← hc, mul_inv_cancel₀ hne]
    have : (1 : SectionRing κ D) ∈
        (((isoProj hκ hD f).hom x : AlgebraicGeometry.Proj (secGrade (secFamily κ D))).asHomogeneousIdeal.toIdeal) := by
      rw [h1]; exact Ideal.mul_mem_right _ _ hmem'
    exact ((isoProj hκ hD f).hom x : AlgebraicGeometry.Proj (secGrade (secFamily κ D))).isPrime.ne_top
      ((Ideal.eq_top_iff_one _).2 this)
  · ext x
    exact mem_basicOpen_glueHom hκ hD hm hg0 g.2 x

end KLOS

end
