module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseHilbDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseAbel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbanesePSpace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny

set_option maxSynthPendingDepth 3

/-!
# Existence part of the universal property of the Jacobian (node AV-E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
  Stacks.RigidifiedPicard
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f] [IsCurve k f]
  (hdim : ∀ s, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
  {J : Grp (Over (Spec (.of k)))} (e : yonedaGrp.obj J ≅ functorZero f hdim σ hσ)
  [Smooth J.X.hom] [IsCommMonObj J.X]

omit [Smooth J.X.hom] [IsCommMonObj J.X] in
/-- The point `(x, σ, …, σ)` of `X^{n+1}` as a morphism `X ⟶ X^{n+1}`. -/
def basePointedEmbedding (n : ℕ) : Over.mk f ⟶ fibrePower f (n + 1) :=
  Pi.lift fun i => if i = 0 then 𝟙 _ else sectionPoint f σ hσ (Over.mk f)

omit [Smooth J.X.hom] [IsCommMonObj J.X] in
theorem sectionPoint_comp_eq_one {M : Over (Spec (.of k))} [GrpObj M] (a : Over.mk f ⟶ M)
    (ha : sectionPoint f σ hσ (𝟙_ (Over (Spec (.of k)))) ≫ a = η[M]) :
    sectionPoint f σ hσ (Over.mk f) ≫ a = 1 := by
  have : sectionPoint f σ hσ (Over.mk f) =
      toUnit (Over.mk f) ≫ sectionPoint f σ hσ (𝟙_ (Over (Spec (.of k)))) :=
    (comp_sectionPoint f σ hσ (toUnit (Over.mk f))).symm
  rw [this, Category.assoc, ha, Hom.one_def]

omit [Smooth J.X.hom] [IsCommMonObj J.X] in
/-- If `a_i` is `a` at `i = 0` and `1` elsewhere, the product is `a`; used for `(x,σ,…,σ)`. -/
theorem basePointedEmbedding_comp_prod {M : Over (Spec (.of k))} [GrpObj M] [IsCommMonObj M]
    (n : ℕ) (a : Over.mk f ⟶ M) (ha : sectionPoint f σ hσ (Over.mk f) ≫ a = 1) :
    basePointedEmbedding f σ hσ n ≫
      ∏ i : Fin (n + 1), (Pi.π (fun _ : Fin (n + 1) => Over.mk f) i ≫ a) = a := by
  let P := basePointedEmbedding f σ hσ n
  let m : (fibrePower f (n + 1) ⟶ M) →* (Over.mk f ⟶ M) :=
    { toFun := fun b => P ≫ b
      map_one' := by simp [Hom.one_def]
      map_mul' := fun b c => MonObj.comp_mul P b c }
  have h : P ≫ ∏ i : Fin (n + 1), (Pi.π (fun _ : Fin (n + 1) => Over.mk f) i ≫ a) =
      ∏ i : Fin (n + 1), P ≫ (Pi.π (fun _ : Fin (n + 1) => Over.mk f) i ≫ a) := map_prod m _ _
  rw [h, Fin.prod_univ_succ]
  have h0 : P ≫ (Pi.π (fun _ : Fin (n + 1) => Over.mk f) 0 ≫ a) = a := by
    simp [P, basePointedEmbedding]
  have h1 : ∀ i : Fin n, P ≫ (Pi.π (fun _ : Fin (n + 1) => Over.mk f) i.succ ≫ a) = 1 := by
    intro i
    simp [P, basePointedEmbedding, Fin.succ_ne_zero, ha]
  rw [h0, Finset.prod_eq_one (fun i _ => h1 i), mul_one]

/-- **Universal property of the Jacobian, existence (morphism version).** -/
theorem exists_comp_abelJacobi_eq (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety k B] (φ : Over.mk f ⟶ B)
    (hφ : sectionPoint f σ hσ (𝟙_ (Over (Spec (.of k)))) ≫ φ = η[B]) :
    ∃ h : J.X ⟶ B, abelJacobi f hdim σ hσ e ≫ h = φ := by
  obtain ⟨H, hH, hprops, -⟩ := Stacks.Hilbert.exists_hilbertSchemes_of_isCurve k f
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * genus f := ⟨_, rfl⟩
  have hd : 2 * (genus f : ℤ) - 1 ≤ ((n + 1 : ℕ) : ℤ) := by subst hn; push_cast; omega
  have hvar : IsVariety k (H (n + 1)).hom := (hprops (n + 1)).1
  have hsm : SmoothOfRelativeDimension (n + 1) (H (n + 1)).hom := (hprops (n + 1)).2.1
  haveI : IsIntegral (H (n + 1)).left := hvar.toIsIntegral
  haveI : Smooth (H (n + 1)).hom := hsm.smooth (n + 1) _
  haveI : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  haveI : IsNormal (H (n + 1)).left := isNormal_of_smooth (H (n + 1)).hom
  obtain ⟨Φ, hΦ⟩ := exists_sum_descent f σ hσ hH B φ (n + 1)
  let pm := Stacks.Hilbert.symmetricPowerMap hH (n + 1)
  let gam := abelHilb f hdim σ hσ e hH (n + 1)
  have hlp : Stacks.ProjectiveBundle.IsLocallyProjectiveSpace gam.left (n + 1 - genus f) :=
    isLocallyProjectiveSpace_abelMorphism f hdim σ hσ _ _ (hH (n + 1)) J e hd
  have : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
  haveI : Smooth (Over.mk f).hom := inferInstanceAs (Smooth f)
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
  have hΦB : Φ ≫ B.hom = (H (n + 1)).hom := by
    rw [← cancel_epi pm.left, ← Category.assoc, hΦ, Over.w, Over.w]
  have hgam : gam.left ≫ J.X.hom = (H (n + 1)).hom := Over.w gam
  haveI : B.left.IsSeparated := isSeparated_of_hom B.hom
  haveI : IsReduced J.X.left := isReduced_of_smooth J.X.hom
  obtain ⟨h₀, hh₀⟩ := exists_comp_eq_of_fibre_const gam.left Φ
    (isClosedMap_of_isLocallyProjectiveSpace _ _ hlp)
    (isIso_app_of_isLocallyProjectiveSpace _ _ hlp)
    (fun x x' hx => eq_of_isLocallyProjectiveSpace gam.left _ hlp J.X.hom B Φ
      (by rw [hΦB, hgam]) x x' hx)
  let h : J.X ⟶ B := Over.homMk h₀ (by
    rw [← cancel_epi gam.left, ← Category.assoc, hh₀, hΦB, hgam])
  refine ⟨h, ?_⟩
  have key : pm ≫ gam ≫ h = sumHom f B φ (n + 1) := by
    ext1
    show pm.left ≫ gam.left ≫ h₀ = (sumHom f B φ (n + 1)).left
    rw [hh₀, hΦ]
  have P1 : basePointedEmbedding f σ hσ n ≫ sumHom f B φ (n + 1) = φ :=
    basePointedEmbedding_comp_prod f σ hσ n φ (sectionPoint_comp_eq_one f σ hσ φ hφ)
  have P2 : basePointedEmbedding f σ hσ n ≫ abelPowerHom f hdim σ hσ e (n + 1) =
      abelJacobi f hdim σ hσ e := by
    rw [abelPowerHom_eq_prod]
    exact basePointedEmbedding_comp_prod f σ hσ n _ (sectionPoint_comp_eq_one f σ hσ _
      (sectionPoint_comp_abelJacobi f hdim σ hσ e))
  rw [← P2, ← symmetricPowerMap_comp_abelHilb f hdim σ hσ e hH, Category.assoc, Category.assoc,
    key, P1]

/-- **Universal property of the Jacobian, existence**: every morphism `φ : C ⟶ B` to an abelian
variety with `φ(σ) = 0` is `h ∘ abelJacobi` for a homomorphism `h : J ⟶ B`. -/
theorem exists_hom_comp_abelJacobi_eq (hdimX : topologicalKrullDim X ≤ 1)
    (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety k B] (φ : Over.mk f ⟶ B)
    (hφ : sectionPoint f σ hσ (𝟙_ (Over (Spec (.of k)))) ≫ φ = η[B]) :
    ∃ h : J.X ⟶ B, IsMonHom h ∧ abelJacobi f hdim σ hσ e ≫ h = φ := by
  obtain ⟨h, hh⟩ := exists_comp_abelJacobi_eq f hdim σ hσ e B φ hφ
  haveI : IsAbelianVariety k J.X :=
    isAbelianVariety_of_iso_functorZero_field f hdim σ hσ e hdimX
  refine ⟨h, isMonHom_of_unit_comp h ?_, hh⟩
  rw [← sectionPoint_comp_abelJacobi f hdim σ hσ e, Category.assoc, hh, hφ]

end KLOS.AV

end
