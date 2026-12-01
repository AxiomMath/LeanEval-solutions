module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny

set_option maxSynthPendingDepth 3

/-!
# Universal property of the Jacobian: uniqueness and homomorphism property (node AV-E)

* `epi_abelPowerHom`: the Abel morphism `X^{n+1} ⟶ J` is an epimorphism (for `n + 1 ≥ 2g - 1`),
  being `X^{n+1} ⟶ Hilb^{n+1} ⟶ J` with both maps flat and surjective.
* `hom_ext_abelJacobi`: two homomorphisms `J ⟶ A` agreeing on the Abel–Jacobi curve agree.
* `exists_unique_hom_abelJacobi`: existence (`AlbaneseMain`) with the homomorphism property
  (rigidity, `isMonHom_of_unit_comp`) and uniqueness.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Stacks.RigidifiedPicard
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f] [IsCurve k f]
  (hdim : ∀ s, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
  {J : Grp (Over (Spec (.of k)))} (e : yonedaGrp.obj J ≅ functorZero f hdim σ hσ)
  [Smooth J.X.hom] [IsCommMonObj J.X]

/-- The Abel morphism `X^{n+1} ⟶ J` is an epimorphism for `n = 2g`. -/
theorem epi_abelPowerHom : ∃ n : ℕ, Epi (abelPowerHom f hdim σ hσ e (n + 1)) := by
  obtain ⟨H, hH, hprops, -⟩ := Stacks.Hilbert.exists_hilbertSchemes_of_isCurve k f
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * genus f := ⟨_, rfl⟩
  have hd : 2 * (genus f : ℤ) - 1 ≤ ((n + 1 : ℕ) : ℤ) := by subst hn; push_cast; omega
  let pm := Stacks.Hilbert.symmetricPowerMap hH (n + 1)
  let gam := abelHilb f hdim σ hσ e hH (n + 1)
  have hlp : Stacks.ProjectiveBundle.IsLocallyProjectiveSpace gam.left (n + 1 - genus f) :=
    isLocallyProjectiveSpace_abelMorphism f hdim σ hσ _ _ (hH (n + 1)) J e hd
  have hflatu : Flat gam.left := hlp.flat
  have hsurju : Surjective gam.left := hlp.surjective
  have hepiu : Epi gam.left := Flat.epi_of_flat_of_surjective _
  have hepip : Epi pm.left := by
    haveI : Flat pm.left :=
      Stacks.Morphisms.flat_of_isFiniteLocallyFreeOfRank pm.left (Nat.factorial (n + 1))
    haveI : Surjective pm.left :=
      Stacks.Morphisms.surjective_of_isFiniteLocallyFreeOfRank pm.left (Nat.factorial (n + 1))
        (Nat.factorial_ne_zero _)
    exact Flat.epi_of_flat_of_surjective _
  refine ⟨n, ?_⟩
  rw [← symmetricPowerMap_comp_abelHilb f hdim σ hσ e hH]
  exact ⟨fun a b hab => by
    have h1 := congrArg (·.left) hab
    have h1' : pm.left ≫ (gam.left ≫ a.left) = pm.left ≫ (gam.left ≫ b.left) := by
      simpa using h1
    exact Over.OverMorphism.ext ((cancel_epi gam.left).1 ((cancel_epi pm.left).1 h1'))⟩

/-- **Uniqueness**: two homomorphisms `J ⟶ A` with equal composites with `abelJacobi` agree. -/
theorem hom_ext_abelJacobi (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A]
    (h₁ h₂ : J.X ⟶ A) [IsMonHom h₁] [IsMonHom h₂]
    (h : abelJacobi f hdim σ hσ e ≫ h₁ = abelJacobi f hdim σ hσ e ≫ h₂) : h₁ = h₂ := by
  obtain ⟨n, hn⟩ := epi_abelPowerHom f hdim σ hσ e
  rw [← cancel_epi (abelPowerHom f hdim σ hσ e (n + 1)), abelPowerHom_eq_prod]
  have key : ∀ g : J.X ⟶ A, IsMonHom g → (∏ i : Fin (n + 1),
      (Pi.π (fun _ : Fin (n + 1) => Over.mk f) i ≫ abelJacobi f hdim σ hσ e)) ≫ g =
      ∏ i : Fin (n + 1), (Pi.π (fun _ : Fin (n + 1) => Over.mk f) i ≫ (abelJacobi f hdim σ hσ e ≫ g)) := by
    intro g hg
    let m : (fibrePower f (n + 1) ⟶ J.X) →* (fibrePower f (n + 1) ⟶ A) :=
      { toFun := fun b => b ≫ g
        map_one' := by simp [Hom.one_def]
        map_mul' := fun b c => MonObj.mul_comp b c g }
    have := map_prod m (fun i : Fin (n + 1) =>
      Pi.π (fun _ : Fin (n + 1) => Over.mk f) i ≫ abelJacobi f hdim σ hσ e) Finset.univ
    exact this.trans (Finset.prod_congr rfl fun i _ => by simp [m])
  rw [key h₁ ‹_›, key h₂ ‹_›, h]

/-- **Universal property of the Jacobian of a pointed curve over any field**: every morphism
`φ : X ⟶ A` to an abelian variety with `φ(σ) = 0` is `h ∘ abelJacobi` for a unique
homomorphism `h : J ⟶ A`. -/
theorem exists_unique_hom_abelJacobi (hdimX : topologicalKrullDim X ≤ 1)
    (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety k A]
    (φ : Over.mk f ⟶ A) (hφ : sectionPoint f σ hσ (𝟙_ (Over (Spec (.of k)))) ≫ φ = η[A]) :
    ∃! h : J.X ⟶ A, IsMonHom h ∧ abelJacobi f hdim σ hσ e ≫ h = φ := by
  haveI : IsAbelianVariety k J.X :=
    isAbelianVariety_of_iso_functorZero_field f hdim σ hσ e hdimX
  obtain ⟨h, hh⟩ := exists_comp_abelJacobi_eq f hdim σ hσ e A φ hφ
  have hunit : η[J.X] ≫ h = η[A] := by
    rw [← sectionPoint_comp_abelJacobi f hdim σ hσ e, Category.assoc, hh, hφ]
  haveI : IsMonHom h := isMonHom_of_unit_comp h hunit
  refine ⟨h, ⟨inferInstance, hh⟩, fun h' ⟨hm', hh'⟩ => ?_⟩
  exact hom_ext_abelJacobi f hdim σ hσ e A h' h (hh'.trans hh.symm)

end KLOS.AV

end
