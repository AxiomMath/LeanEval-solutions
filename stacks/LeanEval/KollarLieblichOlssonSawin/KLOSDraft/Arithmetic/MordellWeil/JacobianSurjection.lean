module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Albanese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Image
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.GenCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.LefschetzGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.JacobianBridge

set_option maxSynthPendingDepth 3

/-!
# Every abelian variety is a quotient of a Jacobian

For an abelian variety `B` over an infinite field `F` of characteristic `0` there is a pointed
smooth projective geometrically irreducible curve `Γ/F` whose Jacobian `J` (an abelian variety with
`J(F) ≃ Pic⁰(Γ)`, as in `exists_abelianVariety_homPoints`) surjects onto `B` by a homomorphism.

Route: Bertini gives a smooth geometrically irreducible curve `Γ ⊂ B` through `0` that generates
`B` (`exists_generating_curve`, EXTERNAL); the Albanese property of the Jacobian
(`exists_albanese_jacobian`, EXTERNAL packaging of `KLOS.AV.jacobian_albanese`) gives a
homomorphism `φ : J ⟶ B` with `φ ∘ AJ = jj`; its image is an abelian subvariety (`exists_image`)
containing `Γ`, hence all of `B`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.JacSurj

variable (F : Type u) [Field F]

/-- (EXTERNAL, Bertini) **A generating pointed curve on an abelian variety.**  Over an infinite
field `F` of characteristic `0` every abelian variety `B` receives a morphism `jj` from a smooth
projective geometrically irreducible curve `Γ` with a rational point `σ`, `jj(σ) = 0`, such that no
proper abelian subvariety of `B` contains `ι(Γ)`.  Proof: take `Γ` to be a smooth geometrically
irreducible complete-intersection curve in a projective embedding of `B` through `0` (Bertini,
`KLOSDraft/Bertini`; for `dim B ≥ 2` it is a general linear section by hypersurfaces of large
degree, geometrically irreducible and smooth in characteristic `0`, containing `0`); a Lefschetz
argument (`π₁`/Albanese surjectivity of ample sections, `Pic`-connectedness) shows that it is
not contained in a proper abelian subvariety (or: its Jacobian maps onto `B`).  For `dim B = 0`
take `Γ = ℙ¹`, for `dim B = 1` take `Γ = B` (with `σ = 0`). -/
theorem exists_generating_curve [CharZero F] [Infinite F]
    (B : Over (Spec (.of F))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety F B] :
    ∃ (C : Scheme.{u}) (f : C ⟶ Spec (.of F)) (_ : IsCurve F f) (_ : IsProper f) (_ : Smooth f)
      (_ : GeometricallyIrreducible f) (_ : IsProjectiveVariety F f)
      (_ : topologicalKrullDim C ≤ 1) (σ : Spec (.of F) ⟶ C) (hσ : σ ≫ f = 𝟙 _)
      (jj : Over.mk f ⟶ B), Over.homMk σ (by simpa using hσ) ≫ jj = η[B] ∧
      ∀ (B' : Over (Spec (.of F))) [GrpObj B'] [IsAbelianVariety F B'] (i : B' ⟶ B) [IsMonHom i],
        IsClosedImmersion i.left → ∀ j' : Over.mk f ⟶ B', j' ≫ i = jj → Function.Surjective i.left := by
  obtain ⟨g, hg⟩ := abelianVariety_dim_finite F B
  rcases Nat.lt_or_ge g 2 with hg2 | hg2
  · rcases Nat.lt_or_ge g 1 with hg1 | hg1
    · -- g = 0
      have g0 : g = 0 := by omega
      subst g0
      have hiso := abelianVariety_dim_zero F B (by simpa using hg)
      obtain ⟨C, f, h1, h2, h3, h4, h5, h6, σ, hσ⟩ := exists_pointed_curve F
      refine ⟨C, f, h1, h2, h3, h4, h5, h6, σ, hσ, Over.homMk (f ≫ inv B.hom) ?_, ?_, ?_⟩
      · simp
      · ext
        simp only [Over.comp_left, Over.homMk_left, Category.assoc]
        have : (η[B].left : Spec (.of F) ⟶ B.left) ≫ B.hom = 𝟙 _ := by simpa using Over.w η[B]
        rw [reassoc_of% hσ]
        rw [← cancel_mono B.hom]
        simpa using this.symm
      · intro B' _ _ i _ _ j' _ y
        refine ⟨(η[B'].left : Spec (.of F) ⟶ B'.left) (genericPoint (Spec (.of F))), ?_⟩
        have hinj : Function.Injective B.hom := B.hom.isOpenEmbedding.injective
        exact hinj (Subsingleton.elim _ _)
    · -- g = 1
      have g1 : g = 1 := by omega
      subst g1
      haveI := abelianVariety_smooth F B
      haveI := abelianVariety_projective F B
      haveI : IsCurve F B.hom := ⟨by simpa using hg⟩
      refine ⟨B.left, B.hom, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, hg.le, η[B].left, by simp, 𝟙 B, ?_, ?_⟩
      · ext; simp
      · intro B' _ _ i _ _ j' hj
        have h : j'.left ≫ i.left = 𝟙 _ := by simpa using congrArg (fun k => k.left) hj
        intro y
        refine ⟨j'.left y, ?_⟩
        have := Scheme.Hom.comp_apply j'.left i.left y
        rw [h] at this
        exact this.symm.trans (by rfl)
  · -- g ≥ 2
    obtain ⟨C, f, h1, h2, h3, h4, h5, emb, hemb, hf, σ, hσ, h0, A, hAi, hA, m, hm, s, hci⟩ :=
      bertini_ci_curve F B g hg2 hg
    haveI := h1; haveI := h2; haveI := h3; haveI := h4; haveI := hemb; haveI := hAi
    refine ⟨C, f, h1, h2, h3, h4, h5, ?_, σ, hσ, Over.homMk emb hf, ?_, ?_⟩
    · rw [h1.topologicalKrullDim_eq_one]
    · ext; simpa using h0
    · exact lefschetz_ci_generates F B g hg2 hg C f emb hf σ hσ h0 A hA m hm s hci


/-- (EXTERNAL) **Jacobian with Albanese property** for a pointed curve over a field of
characteristic `0`: an abelian variety `J` with `J(F) ≃+ Pic⁰(Γ)` (the `J` of
`exists_abelianVariety_homPoints`) and a pointed morphism `AJ : Γ ⟶ J` through which every pointed
morphism to an abelian variety factors by a homomorphism.  This is
`KLOS.AV.jacobian_albanese` for `J = jacobianGrp B hX hk fb σ hσ`; it only remains to produce the
isomorphism `e : yonedaGrp.obj J ≅ functorZero f hdim σ hσ` between the Jacobian of
`CurvePicard/Jacobian.lean` and the rigidified `Pic⁰` functor (both represent `Pic⁰_{Γ/F,σ}`),
and to see `SmoothOfRelativeDimension 1 f`. -/
theorem exists_albanese_jacobian [CharZero F]
    (C : Scheme.{u}) (f : C ⟶ Spec (.of F)) [IsCurve F f] [IsProper f] [Smooth f]
    [GeometricallyIrreducible f] [IsProjectiveVariety F f]
    (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of F) ⟶ C) (hσ : σ ≫ f = 𝟙 _) :
    ∃ (J : Over (Spec (.of F))) (_ : GrpObj J) (_ : IsCommMonObj J) (_ : IsAbelianVariety F J),
      Nonempty (Additive (𝟙_ (Over (Spec (.of F))) ⟶ J) ≃+ picardDegreeZero F f hdim) ∧
      ∃ AJ : Over.mk f ⟶ J, Over.homMk σ (by simpa using hσ) ≫ AJ = η[J] ∧
        ∀ (A : Over (Spec (.of F))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety F A]
          (φ : Over.mk f ⟶ A), Over.homMk σ (by simpa using hσ) ≫ φ = η[A] →
          ∃ h : J ⟶ A, IsMonHom h ∧ AJ ≫ h = φ :=
  KLOS.MordellWeil.Jacobian.exists_albanese_jacobian_aux F C f hdim σ hσ

end KLOS.MordellWeil.JacSurj

namespace KLOS.MordellWeil

/-- **Every abelian variety over an infinite field of characteristic `0` is a quotient of the
Jacobian of a pointed curve.**  There are a pointed smooth projective geometrically irreducible
curve `(C, σ)` over `F`, an abelian variety `J` with `J(F) ≃+ Pic⁰(C)` and a surjective
homomorphism `J ⟶ B`. -/
theorem exists_jacobian_surjection (F : Type u) [Field F] [CharZero F] [Infinite F]
    (B : Over (Spec (.of F))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety F B] :
    ∃ (C : Scheme.{u}) (f : C ⟶ Spec (.of F)) (_ : IsCurve F f) (_ : IsProper f) (_ : Smooth f)
      (_ : GeometricallyIrreducible f) (_ : IsProjectiveVariety F f)
      (hdim : topologicalKrullDim C ≤ 1) (σ : Spec (.of F) ⟶ C) (_ : σ ≫ f = 𝟙 _)
      (J : Over (Spec (.of F))) (_ : GrpObj J) (_ : IsCommMonObj J) (_ : IsAbelianVariety F J)
      (φ : J ⟶ B),
      IsMonHom φ ∧ Function.Surjective φ.left ∧
        Nonempty (Additive (𝟙_ (Over (Spec (.of F))) ⟶ J) ≃+ picardDegreeZero F f hdim) := by
  obtain ⟨C, f, h1, h2, h3, h4, h5, hdim, σ, hσ, jj, hjj, hgen⟩ := JacSurj.exists_generating_curve F B
  obtain ⟨J, g1, g2, g3, hJ, AJ, hAJ, hu⟩ := JacSurj.exists_albanese_jacobian F C f hdim σ hσ
  obtain ⟨φ, hφ, hφjj⟩ := hu B jj hjj
  obtain ⟨D, gD, hD, p, i, hp, hi, hps, hic, hpi⟩ := KLOS.AV.exists_image J B φ
  refine ⟨C, f, h1, h2, h3, h4, h5, hdim, σ, hσ, J, g1, g2, g3, φ, hφ, ?_, hJ⟩
  have hsurj : Function.Surjective i.left := by
    refine hgen D i hic (AJ ≫ p) ?_
    rw [Category.assoc, hpi, hφjj]
  rw [← hpi]
  simpa using hsurj.comp hps

end KLOS.MordellWeil

end
