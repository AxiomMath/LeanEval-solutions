module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2Bridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Pos
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.AsymptoticRiemannRoch
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ClosedImmersionTransport

set_option maxSynthPendingDepth 3

/-!
# The Hilbert polynomial of `D_y ⊂ ℙ^m_k` and the Snapper number `(ι^*O(1))^d · D_y`

Asymptotic Riemann–Roch (Stacks 0BJ8) on the integral closed subscheme `Z = D_y` with the ample
sheaf `i^*ι^*O(1)` gives `dim_k Γ(Z, O(n)) = (deg/d!) n^d + lower` for `n ≫ 0`; the single
external input is `hilbertFn_eq_h0` : `dim_k Γ(Z, O(n)) = dim_k (k[x]/𝔭)_n` for `n ≫ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.Chow.N1.Calc.Emb2

open KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

instance (ι : X ⟶ PS m k) (z : X) [IsClosedImmersion ι] :
    SheafOfModules.IsInvertible (Stacks.Chow.integralComponentAt z).subscheme.presheaf
      (Stacks.Chow.integralComponentAt z).subscheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj (O1 ι)) := by
  have h : Stacks.Ample.IsInvertibleModule _
      ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj (O1 ι)) := by
    haveI : Stacks.Ample.IsInvertibleModule X (O1 ι) := O1_invertible ι
    infer_instance
  exact h

/-- `O1 ι` is ample (pullback of the ample `O(1)` along a closed immersion). -/
theorem O1_isAmple (ι : X ⟶ PS m k) [IsClosedImmersion ι] : Scheme.Modules.IsAmple X (O1 ι) := by
  have hP : Scheme.Modules.IsAmple (projectiveSpaceOver m (Spec (.of k)))
      (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf m (Spec (.of k))) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).mpr
      (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf (n := m) (S := Spec (.of k)))
  haveI : IsClosedImmersion (ι ≫ (projModelIso k m).hom) := inferInstance
  exact Scheme.Modules.isAmple_pullback_of_isClosedImmersion (ι ≫ (projModelIso k m).hom) _ hP

/-- **(E2b-core.)** Let `ι : X ↪ ℙ^m_k` be a closed immersion over `k`, `z ∈ X`,
`Z = closure {z}` with its reduced structure and `i : Z ↪ X`.  The restriction maps
`k[x]_n → Γ(Z, (i^*ι^*O(1))^{⊗n})` exist as `k`-linear maps `φ n`; for `n ≫ 0` they are surjective,
and `φ n F = 0` iff `F ∈ 𝔭`, where `𝔭` is the homogeneous prime of `ι z`.
Intended proof: `Z = Proj k[x]/𝔭` (`Stacks.ClosedSubschemeProjQuotient.projQuotientIso`, Tag 03GL);
`φ n` is the pullback of the canonical section `degreeSection` (Stacks 01M7/01MN); the kernel
statement is `ClosedSubschemeProjQuotient.quotientMk_coe_eq_zero_iff` (Tag 0BXK) together with
`I(Z) = 𝔭` (`𝔭` is prime and `V₊(𝔭) = Z` is reduced); surjectivity is the twisted ideal sheaf
sequence `0 → I_Z(n) → O(n) → O_Z(n) → 0` with `H¹(ℙ, I_Z(n)) = 0` for `n ≫ 0`
(`Stacks.ProjectiveSpace.Cohomology.surjective_twistedSectionsAddHom_of_isZero_firstCohomology`
and Serre vanishing, Tag 01YS(4)); finally the twist spellings `projectiveSpaceTwistingSheaf` /
`twistingSheaf 𝒮` / `tensorPower` are identified. -/
theorem exists_restriction_maps [IsProper f] (ι : X ⟶ PS m k) [IsClosedImmersion ι]
    (hf : f = ι ≫ projModelToSpec k m) (z : X) :
    haveI : IsProper ((Stacks.Chow.integralComponentAt z).subschemeι ≫ f) := inferInstance
    ∃ φ : ∀ n : ℕ, Vt m n k →ₗ[k] ↑(globalSectionsOverField k
        ((Stacks.Chow.integralComponentAt z).subschemeι ≫ f)
        (tensorPower (Stacks.Chow.integralComponentAt z).subscheme.presheaf
          (Stacks.Chow.integralComponentAt z).subscheme.ringCatSheaf.2
          ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj (O1 ι))
          (n : ℤ))),
      (∀ᶠ n : ℕ in Filter.atTop, Function.Surjective (φ n)) ∧
      ∀ (n : ℕ) (F : Vt m n k), φ n F = 0 ↔ (F : Poly m k) ∈ (ι.base z).asHomogeneousIdeal.toIdeal := by
  exact exists_restriction_maps' ι hf z

/-- Hilbert function of `k[x]/𝔭_z` equals `h⁰(Z, O_Z(n))` for `n ≫ 0`: rank–nullity from
`exists_restriction_maps`. -/
theorem hilbertFn_eq_h0 [IsProper f] (ι : X ⟶ PS m k) [IsClosedImmersion ι]
    (hf : f = ι ≫ projModelToSpec k m) (z : X) :
    haveI : IsProper ((Stacks.Chow.integralComponentAt z).subschemeι ≫ f) := inferInstance
    ∀ᶠ n : ℕ in Filter.atTop,
      Module.finrank k (globalSectionsOverField k
        ((Stacks.Chow.integralComponentAt z).subschemeι ≫ f)
        (tensorPower (Stacks.Chow.integralComponentAt z).subscheme.presheaf
          (Stacks.Chow.integralComponentAt z).subscheme.ringCatSheaf.2
          ((Scheme.Modules.pullback (Stacks.Chow.integralComponentAt z).subschemeι).obj (O1 ι))
          (n : ℤ))) =
      Module.finrank k (quotPiece (ι.base z).asHomogeneousIdeal.toIdeal n) := by
  obtain ⟨φ, hsurj, hker⟩ := exists_restriction_maps ι hf z
  filter_upwards [hsurj] with n hn
  set I := (ι.base z).asHomogeneousIdeal.toIdeal
  let ψ : Vt m n k →ₗ[k] (Poly m k ⧸ I) :=
    (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict (Vt m n k)
  have hrange : LinearMap.range ψ = quotPiece I n := by
    simp [ψ, quotPiece, LinearMap.range_domRestrict]
  have hkerEq : LinearMap.ker (φ n) = LinearMap.ker ψ := by
    ext F
    simp only [LinearMap.mem_ker, ψ, LinearMap.domRestrict_apply, hker]
    simp [Ideal.Quotient.eq_zero_iff_mem]
  have e1 := (φ n).quotKerEquivOfSurjective hn
  have e2 := ψ.quotKerEquivRange
  rw [← hrange]
  rw [← e1.finrank_eq]
  rw [← e2.finrank_eq]
  rw [Submodule.quotEquivOfEq _ _ hkerEq |>.finrank_eq]

/-- **(E2b.)** For a closed immersion `ι : X ↪ ℙ^m_k` over `k` with `dim X = d+1` and `y` of
codimension one, the Hilbert function of `k[x]/𝔭_y` is for `n ≫ 0` a polynomial of degree exactly
`d` with `d! · lead coeff = (ι^*O(1))^d · D_y`.  By asymptotic Riemann–Roch on `D_y`
(`asymptotic_riemann_roch`) and `hilbertFn_eq_h0`. -/
theorem exists_hilbDeg_O1 [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    [IsProper f] (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (ι : X ⟶ PS m k) (hι : IsClosedImmersion ι) (hf : f = ι ≫ projModelToSpec k m)
    (y : CodimOne X) :
    ∃ δ : ℕ, IsHilbDeg (ι.base y.1).asHomogeneousIdeal.toIdeal d δ ∧
      (δ : ℤ) = KLOS.degree k f d (O1 ι) y := by
  haveI := hι
  set I := Stacks.Chow.integralComponentAt y.1 with hI
  set Z := I.subscheme with hZ
  set i := I.subschemeι with hi
  haveI : IsIntegral Z := Stacks.Chow.isIntegral_integralComponentAt y.1
  have hdZ : topologicalKrullDim Z = (d : WithBot ℕ∞) := by
    rw [hZ, hI, DegFacts.dim_integralComponentAt, DegFacts.height_codimOne (f := f) d hdX y.1 y.2]
    rfl
  have hampZ : Scheme.Modules.IsAmple Z ((Scheme.Modules.pullback i).obj (O1 ι)) :=
    Scheme.Modules.isAmple_pullback_of_isClosedImmersion i _ (O1_isAmple ι)
  obtain ⟨hpos, P, hPdeg, hev⟩ := asymptotic_riemann_roch k (i ≫ f) d hdZ
    ((Scheme.Modules.pullback i).obj (O1 ι)) hampZ
  have hdeg : (degreeWithRespectTo k (i ≫ f) (𝟙 Z) d hdZ ((Scheme.Modules.pullback i).obj (O1 ι))
      hampZ : ℤ) = KLOS.degree k f d (O1 ι) y := by
    have hker : topologicalKrullDim i.ker.subscheme ≤ (d : WithBot ℕ∞) := by
      rw [hi, Scheme.IdealSheafData.ker_subschemeι]; exact hdZ.le
    have h1 := intersectionNumber_subschemeι_ker_eq k f i d hdZ hker (fun _ => O1 ι)
    have h2 : topologicalKrullDim (primeDivisorOf y).idealSheaf.subscheme ≤ (d : WithBot ℕ∞) :=
      hdZ.le
    unfold KLOS.degree
    rw [dif_pos h2]
    unfold degreeWithRespectTo selfIntersectionNumber
    rw [h1]
    exact intersectionNumber_congr_ideal k f (Scheme.IdealSheafData.ker_subschemeι I) d hker h2 _
  set D := degreeWithRespectTo k (i ≫ f) (𝟙 Z) d hdZ ((Scheme.Modules.pullback i).obj (O1 ι))
    hampZ with hD
  have hfac : (0 : ℚ) < (d.factorial : ℚ) := by positivity
  have hDpos : (0 : ℚ) < (D : ℚ) := by
    have := mul_pos hpos hfac
    rwa [div_mul_cancel₀ _ hfac.ne'] at this
  have hDpos' : 0 < D := by exact_mod_cast hDpos
  refine ⟨D.toNat, ⟨Polynomial.C ((D : ℚ) / d.factorial) * Polynomial.X ^ d + P, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hlt : P.degree < (Polynomial.C ((D : ℚ) / d.factorial) * Polynomial.X ^ d).degree := by
      rw [Polynomial.degree_C_mul_X_pow d hpos.ne']
      exact hPdeg
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_C_mul_X_pow d _ hpos.ne']
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
      Polynomial.coeff_eq_zero_of_degree_lt hPdeg, add_zero]
    exact hpos
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_pos rfl,
      Polynomial.coeff_eq_zero_of_degree_lt hPdeg, add_zero, div_mul_cancel₀ _ hfac.ne']
    exact_mod_cast (Int.toNat_of_nonneg hDpos'.le).symm
  · filter_upwards [hev, hilbertFn_eq_h0 ι hf y.1] with n h1 h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [← h1, ← h2]
  · rw [← hdeg]; exact Int.toNat_of_nonneg hDpos'.le

end KLOS.Chow.N1.Calc.Emb2

end
