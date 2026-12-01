module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseSetup

set_option maxSynthPendingDepth 3

/-!
# Bookkeeping for the Abel morphisms of the Jacobian (node AV-E)

* `thetaSigma d` : the class `[𝒪_X(d σ)]` in `Pic(X)`.
* `abelHilb d : Hilb^d ⟶ J` : the Abel morphism with `θ = 𝒪(dσ)`.
* `symmetricPowerMap_comp_abelHilb` : `Xᵈ ⟶ Hilb^d ⟶ J` is `abelPowerHom d`.
* `abelPowerHom_eq_prod` : `abelPowerHom d = ∏ᵢ prᵢ ≫ abelJacobi` in the group `Hom(Xᵈ, J)`.
* `basePoint_abelJacobi` : `abelJacobi σ = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Stacks.RigidifiedPicard
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f]
  (hdim : ∀ s, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _)

/-- The class of `𝒪_X(d σ)` in `Pic(X)`. -/
def thetaSigma (d : ℕ) : Stacks.Picard.ofScheme X :=
  haveI : IsIso (pullback.fst f (𝟙 (Spec (.of k)))) := inferInstance
  Stacks.Picard.schemePullbackClass (inv (pullback.fst f (𝟙 (Spec (.of k)))))
    (Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f)
      (Over.mk (𝟙 (Spec (.of k)))) fun _ : Fin d => sectionPoint f σ hσ (Over.mk (𝟙 (Spec (.of k))))))

/-- Pulled back to `X_T`, `θ = 𝒪(dσ)` is the Abel class of the family `σ_T + ⋯ + σ_T`. -/
theorem schemePullbackClass_thetaSigma (d : ℕ) (T : Over (Spec (.of k))) :
    Stacks.Picard.schemePullbackClass (pullback.fst f T.hom) (thetaSigma f σ hσ d) =
      Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) T
        fun _ : Fin d => sectionPoint f σ hσ T) := by
  let T₀ : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
  let g : T ⟶ T₀ := Over.homMk T.hom (by simp [T₀])
  have h := Stacks.Hilbert.abelClass_baseChange g
    (Stacks.Hilbert.familyOfPoints (Over.mk f) T₀ fun _ : Fin d => sectionPoint f σ hσ T₀)
  rw [Stacks.Hilbert.baseChange_familyOfPoints] at h
  simp only [comp_sectionPoint] at h
  unfold thetaSigma
  rw [Stacks.Picard.schemePullbackClass_comp]
  have h2 : pullback.fst f T.hom ≫ inv (pullback.fst f (𝟙 (Spec (.of k)))) = bcMap f g := by
    rw [IsIso.comp_inv_eq]
    exact (bcMap_fst f g).symm
  rw [h2]
  exact h


/-- `θ = 𝒪(dσ)` has degree `d` on every fibre. -/
theorem relativeInvertibleDegreeHomAt_thetaSigma (d : ℕ) (s : Spec (.of k)) :
    relativeInvertibleDegreeHomAt f hdim s (thetaSigma f σ hσ d) = d := by
  have h := schemePullbackClass_thetaSigma f σ hσ d (Over.mk (𝟙 (Spec (.of k))))
  have h2 := relativeInvertibleDegreeHomAt_abelClass_familyOfPoints f hdim
    (Over.mk (𝟙 (Spec (.of k)))) (fun _ : Fin d => sectionPoint f σ hσ (Over.mk (𝟙 (Spec (.of k)))))
    s
  rw [← h, relativeInvertibleDegreeHomAt_fst f hdim] at h2
  exact h2

variable {J : Grp (Over (Spec (.of k)))} (e : yonedaGrp.obj J ≅ functorZero f hdim σ hσ)
  {H : ℕ → Over (Spec (.of k))}
  (hH : ∀ d, Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) (H d) d)

/-- The Abel morphism `Hilb^d ⟶ J` with `θ = 𝒪(dσ)`. -/
def abelHilb (d : ℕ) : H d ⟶ J.X :=
  abelMorphism f hdim σ hσ (thetaSigma f σ hσ d) (relativeInvertibleDegreeHomAt_thetaSigma f hdim σ hσ d)
    (hH d) J e

/-- The class classified by the neutral morphism `T ⟶ J` is zero. -/
theorem representedClass_one (T : Over (Spec (.of k))) :
    representedClass f hdim σ hσ e (1 : T ⟶ J.X) = 0 := by
  have h := representedClass_mul f hdim σ hσ e (1 : T ⟶ J.X) 1
  rw [mul_one] at h
  simpa using h

/-- The Abel class of `n` relative points is the sum of the Abel classes of the single points. -/
theorem abelClass_familyOfPoints_sum {S : Scheme.{u}} (Y T : Over S)
    [SmoothOfRelativeDimension 1 Y.hom] [IsSeparated Y.hom] :
    ∀ {n : ℕ} (x : Fin n → (T ⟶ Y)),
      Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints Y T x) =
        ∑ i, Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints Y T fun _ : Fin 1 => x i)
  | 0, x => by
    rw [Fin.sum_univ_zero]
    exact Stacks.Divisors.picardClass_top
  | n + 1, x => by
    have h : Stacks.Hilbert.familyOfPoints Y T x =
        (Stacks.Hilbert.familyOfPoints Y T fun i => x i.succ).add
          (Stacks.Hilbert.familyOfPoints Y T fun _ : Fin 1 => x 0) :=
      Stacks.Hilbert.HilbertFamily.ext (by
        rw [Stacks.Hilbert.HilbertFamily.add_ideal, Stacks.Hilbert.familyOfPoints_ideal,
          Stacks.Hilbert.familyOfPoints_ideal, Stacks.Hilbert.familyOfPoints_ideal,
          Fin.prod_univ_succ, mul_comm]
        simp)
    rw [h, Stacks.Hilbert.abelClass_add, Fin.sum_univ_succ, add_comm]
    congr 1
    exact abelClass_familyOfPoints_sum Y T _

/-- Base change of the Abel class of `n` relative points. -/
theorem schemePullbackClass_bcMap_abelClass_familyOfPoints {T' T : Over (Spec (.of k))}
    (g : T' ⟶ T) {n : ℕ} (x : Fin n → (T ⟶ Over.mk f)) :
    Stacks.Picard.schemePullbackClass (bcMap f g)
        (Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) T x)) =
      Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) T' fun i => g ≫ x i) := by
  have := Stacks.Hilbert.abelClass_baseChange g (Stacks.Hilbert.familyOfPoints (Over.mk f) T x)
  rwa [Stacks.Hilbert.baseChange_familyOfPoints] at this

/-- Normalisation as an additive homomorphism. -/
def normalizeHom (T : Over (Spec (.of k))) :
    Stacks.Picard.ofScheme (bc f T) →+ Stacks.Picard.ofScheme (bc f T) :=
  AddMonoidHom.id _ - (Stacks.Picard.schemePullbackClassHom (bcProj f T)).comp
    (Stacks.Picard.schemePullbackClassHom (bcSection f σ hσ T))

theorem normalizeHom_apply (T : Over (Spec (.of k))) (c : Stacks.Picard.ofScheme (bc f T)) :
    normalizeHom f σ hσ T c = normalize f σ hσ T c := rfl

/-- `X^d ⟶ Hilb^d ⟶ J` is the Abel morphism `abelPowerHom d` of the fibre power. -/
theorem symmetricPowerMap_comp_abelHilb (d : ℕ) :
    Stacks.Hilbert.symmetricPowerMap hH d ≫ abelHilb f hdim σ hσ e hH d =
      abelPowerHom f hdim σ hσ e d := by
  refine representedClass_injective f hdim σ hσ e (fibrePower f d) ?_
  rw [abelPowerHom, representedClass_classifyingHom, AddEquiv.apply_symm_apply]
  have hm : representedClass f hdim σ hσ e (Stacks.Hilbert.symmetricPowerMap hH d ≫
      abelHilb f hdim σ hσ e hH d) =
      abelNormalized f σ hσ (thetaSigma f σ hσ d) ((hH d).family
        (Stacks.Hilbert.symmetricPowerMap hH d)) := by
    have hs := abelMorphism_spec f hdim σ hσ (thetaSigma f σ hσ d)
      (relativeInvertibleDegreeHomAt_thetaSigma f hdim σ hσ d) (hH d) J e
      (Stacks.Hilbert.symmetricPowerMap hH d)
    unfold representedClass
    rw [abelHilb, hs]
    exact smallEquiv_abelElement f hdim σ hσ (thetaSigma f σ hσ d)
      (relativeInvertibleDegreeHomAt_thetaSigma f hdim σ hσ d) (hH d)
      (Stacks.Hilbert.symmetricPowerMap hH d)
  rw [hm, abelNormalized, abelPowerClass]
  have h1 := Stacks.Hilbert.family_comp_symmetricPowerMap hH d (𝟙 (fibrePower f d))
  simp only [Category.id_comp] at h1
  rw [h1, schemePullbackClass_thetaSigma f σ hσ d (fibrePower f d)]

/-- The Abel–Jacobi morphism sends the base point to the origin. -/
theorem sectionPoint_comp_abelJacobi :
    sectionPoint f σ hσ (𝟙_ (Over (Spec (.of k)))) ≫ abelJacobi f hdim σ hσ e = η[J.X] := by
  have hone := representedClass_one f hdim σ hσ e (𝟙_ (Over (Spec (.of k))))
  have hη : (η[J.X] : 𝟙_ (Over (Spec (.of k))) ⟶ J.X) = 1 := by
    rw [Hom.one_def]
    simp
  refine representedClass_injective f hdim σ hσ e (𝟙_ _) ?_
  rw [hη, hone, abelJacobi, ← Category.assoc]
  have h := representedClass_comp_abelPowerHom f hdim σ hσ e 1
    (sectionPoint f σ hσ (𝟙_ (Over (Spec (.of k)))) ≫ toFibrePowerOne f)
  rw [h]
  simp only [Category.assoc, toFibrePowerOne, Pi.lift_comp_π, Category.comp_id]
  first | exact sub_self _ | (rw [sub_eq_zero]; rfl) | (rw [sub_eq_zero]; congr 1) | simp

/-- The Abel morphism of the fibre power is the product (sum, in the group `J`) of the
Abel–Jacobi morphisms of the factors. -/
theorem abelPowerHom_eq_prod [IsCommMonObj J.X] (d : ℕ) :
    abelPowerHom f hdim σ hσ e d =
      ∏ i : Fin d, (Pi.π (fun _ : Fin d => Over.mk f) i ≫ abelJacobi f hdim σ hσ e) := by
  let φ : (fibrePower f d ⟶ J.X) →* Multiplicative (Stacks.Picard.ofScheme (bc f (fibrePower f d))) :=
    { toFun := fun a => Multiplicative.ofAdd (representedClass f hdim σ hσ e a)
      map_one' := by simpa using representedClass_one f hdim σ hσ e (fibrePower f d)
      map_mul' := fun a b => by simp [representedClass_mul] }
  have hprod : representedClass f hdim σ hσ e
      (∏ i : Fin d, (Pi.π (fun _ : Fin d => Over.mk f) i ≫ abelJacobi f hdim σ hσ e)) =
      ∑ i : Fin d, representedClass f hdim σ hσ e
        (Pi.π (fun _ : Fin d => Over.mk f) i ≫ abelJacobi f hdim σ hσ e) := by
    have h := congrArg Multiplicative.toAdd (map_prod φ
      (fun i : Fin d => Pi.π (fun _ : Fin d => Over.mk f) i ≫ abelJacobi f hdim σ hσ e) Finset.univ)
    refine h.trans ?_
    rw [toAdd_prod]
    rfl
  have hi : ∀ i : Fin d, representedClass f hdim σ hσ e
      (Pi.π (fun _ : Fin d => Over.mk f) i ≫ abelJacobi f hdim σ hσ e) =
      normalize f σ hσ (fibrePower f d)
        (Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) (fibrePower f d)
            fun _ : Fin 1 => Pi.π (fun _ : Fin d => Over.mk f) i) -
          Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) (fibrePower f d)
            fun _ : Fin 1 => sectionPoint f σ hσ (fibrePower f d))) := by
    intro i
    rw [abelJacobi, ← Category.assoc, representedClass_comp, abelPowerHom,
      representedClass_classifyingHom, AddEquiv.apply_symm_apply, abelPowerClass, normalize_bcMap,
      schemePullbackClass_sub', schemePullbackClass_bcMap_abelClass_familyOfPoints,
      schemePullbackClass_bcMap_abelClass_familyOfPoints]
    simp [comp_sectionPoint, toFibrePowerOne]
  refine representedClass_injective f hdim σ hσ e (fibrePower f d) ?_
  rw [abelPowerHom, representedClass_classifyingHom, AddEquiv.apply_symm_apply, hprod]
  simp only [hi]
  rw [abelPowerClass]
  simp only [← normalizeHom_apply f σ hσ]
  rw [← map_sum, Finset.sum_sub_distrib, ← abelClass_familyOfPoints_sum,
    ← abelClass_familyOfPoints_sum]

end KLOS.AV

end
