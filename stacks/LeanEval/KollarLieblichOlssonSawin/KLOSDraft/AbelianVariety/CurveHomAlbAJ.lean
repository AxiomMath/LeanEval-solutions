module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseAbel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomAlbBC

set_option maxSynthPendingDepth 3

/-!
# The Abel–Jacobi morphism commutes with base change of the ground field

For `k ⊆ F`, a pointed curve `(X, f, σ)` over `k` with Jacobian `(J, e)` and its base change
`(X', f', σ')` over `F` with Jacobian `(J', e') = (g^* J, jacobianBaseChangeIso)`:
`abelJacobi f' … e' = (Over.pullback g).map (abelJacobi f … e)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.RigidifiedPicard Opposite
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

section General

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f]
  (hdim : ∀ s, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
  {J : Grp (Over (Spec (.of k)))} (e : yonedaGrp.obj J ≅ functorZero f hdim σ hσ)

/-- Base change of the Abel class of `n` relative points (any `T`, `T'` over `Spec k`). -/
theorem schemePullbackClass_bcMap_abelClass_familyOfPoints' {T' T : Over (Spec (.of k))}
    (g : T' ⟶ T) {n : ℕ} (x : Fin n → (T ⟶ Over.mk f)) :
    Stacks.Picard.schemePullbackClass (bcMap f g)
        (Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) T x)) =
      Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) T' fun i => g ≫ x i) :=
  schemePullbackClass_bcMap_abelClass_familyOfPoints f g x

/-- The class represented by `y ≫ abelJacobi` for a relative point `y : T ⟶ X`:
`[𝒪(y)] - [𝒪(σ_T)]`, normalised along `σ_T`. -/
theorem representedClass_comp_abelJacobi {T : Over (Spec (.of k))} (y : T ⟶ Over.mk f) :
    representedClass f hdim σ hσ e (y ≫ abelJacobi f hdim σ hσ e) =
      normalize f σ hσ T
        (Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) T fun _ : Fin 1 => y) -
          Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) T
            fun _ : Fin 1 => sectionPoint f σ hσ T)) := by
  rw [abelJacobi, ← Category.assoc, representedClass_comp, abelPowerHom,
    representedClass_classifyingHom, AddEquiv.apply_symm_apply, abelPowerClass, normalize_bcMap,
    schemePullbackClass_sub', schemePullbackClass_bcMap_abelClass_familyOfPoints,
    schemePullbackClass_bcMap_abelClass_familyOfPoints]
  simp [comp_sectionPoint, toFibrePowerOne]

section Compare

variable {F : Type u} [Field F] (g : Spec (.of F) ⟶ Spec (.of k))

/-- The base-changed section `σ' : Spec F ⟶ X ×_k Spec F`. -/
def baseSection : Spec (.of F) ⟶ pullback f g :=
  pullback.lift (g ≫ σ) (𝟙 _) (by rw [Category.assoc, hσ]; simp)

@[simp] theorem baseSection_snd : baseSection f σ hσ g ≫ pullback.snd f g = 𝟙 _ :=
  pullback.lift_snd _ _ _

@[simp] theorem baseSection_fst : baseSection f σ hσ g ≫ pullback.fst f g = g ≫ σ :=
  pullback.lift_fst _ _ _

variable [IsProper (pullback.snd f g)] [Smooth (pullback.snd f g)]
  [GeometricallyIrreducible (pullback.snd f g)] [SmoothOfRelativeDimension 1 (pullback.snd f g)]
  (hdim' : ∀ s, topologicalKrullDim ↥((pullback.snd f g).fiber s) ≤ 1)

/-- The base change of the Jacobian represents `Pic⁰` of the base-changed curve. -/
def jacobianBaseChange : yonedaGrp.obj (pullbackGrp g J) ≅
    functorZero (pullback.snd f g) hdim' (baseSection f σ hσ g) (baseSection_snd f σ hσ g) :=
  jacobianBaseChangeIso (IsPullback.of_hasPullback f g) σ hσ (baseSection f σ hσ g)
    (baseSection_snd f σ hσ g) (baseSection_fst f σ hσ g) hdim hdim' J e

/-- The class represented through the base-changed Jacobian. -/
theorem representedClass_jacobianBaseChange {T : Over (Spec (.of F))}
    (b : T ⟶ (pullbackGrp g J).X) :
    representedClass (pullback.snd f g) hdim' (baseSection f σ hσ g) (baseSection_snd f σ hσ g)
        (jacobianBaseChange f hdim σ hσ e g hdim') b =
      Stacks.Picard.schemePullbackClass (bcPaste (IsPullback.of_hasPullback f g) T).hom
        (representedClass f hdim σ hσ e (((Over.mapPullbackAdj g).homEquiv _ _).symm b)) := by
  unfold representedClass
  rw [← smallEquiv_smallSchemePullbackClassHom]
  congr 1

section Transport

theorem pointGraph_fst' {S : Scheme.{u}} (Y T : Over S) (x : T ⟶ Y) :
    Stacks.Hilbert.pointGraph Y T x ≫ pullback.fst Y.hom T.hom = x.left :=
  pullback.lift_fst _ _ _

theorem pointGraph_snd' {S : Scheme.{u}} (Y T : Over S) (x : T ⟶ Y) :
    Stacks.Hilbert.pointGraph Y T x ≫ pullback.snd Y.hom T.hom = 𝟙 T.left :=
  pullback.lift_snd _ _ _


variable [IsSeparated (pullback.snd f g)]

/-- The ideal of a graph is the comparison pullback of the ideal of the graph of the
corresponding point of `X` over `g_! T`. -/
theorem pointIdeal_bcPaste (T : Over (Spec (.of F))) (x : T ⟶ Over.mk (pullback.snd f g)) :
    Stacks.Hilbert.pointIdeal (Over.mk (pullback.snd f g)) T x =
      (Stacks.Hilbert.pointIdeal (Over.mk f) ((Over.map g).obj T)
        (((Over.mapPullbackAdj g).homEquiv _ _).symm x)).comap
          (bcPaste (IsPullback.of_hasPullback f g) T).hom := by
  have hci := Stacks.Hilbert.isClosedImmersion_pointGraph_of_isSeparated (Over.mk f)
    ((Over.map g).obj T) (((Over.mapPullbackAdj g).homEquiv _ _).symm x)
  have key : Stacks.Hilbert.pointGraph (Over.mk (pullback.snd f g)) T x ≫
      (bcPaste (IsPullback.of_hasPullback f g) T).hom =
        Stacks.Hilbert.pointGraph (Over.mk f) ((Over.map g).obj T)
          (((Over.mapPullbackAdj g).homEquiv _ _).symm x) := by
    apply pullback.hom_ext
    · rw [Category.assoc, bcPaste_hom_fst, ← Category.assoc]
      erw [pointGraph_fst', pointGraph_fst']
      rfl
    · rw [Category.assoc, bcPaste_hom_snd]
      erw [pointGraph_snd', pointGraph_snd']
      rfl
  have hsq : IsPullback (Stacks.Hilbert.pointGraph (Over.mk (pullback.snd f g)) T x) (𝟙 T.left)
      (bcPaste (IsPullback.of_hasPullback f g) T).hom
      (Stacks.Hilbert.pointGraph (Over.mk f) ((Over.map g).obj T)
        (((Over.mapPullbackAdj g).homEquiv _ _).symm x)) :=
    IsPullback.of_vert_isIso ⟨by rw [key]; simp⟩
  rw [Stacks.Hilbert.pointIdeal, Stacks.Hilbert.pointIdeal,
    ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← hsq.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

/-- The Abel class of `n` points is compatible with the comparison isomorphism. -/
theorem schemePullbackClass_abelClass_bcPaste (T : Over (Spec (.of F))) {n : ℕ}
    (x : Fin n → (T ⟶ Over.mk (pullback.snd f g))) :
    Stacks.Picard.schemePullbackClass (bcPaste (IsPullback.of_hasPullback f g) T).hom
        (Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk f) ((Over.map g).obj T)
          fun i => ((Over.mapPullbackAdj g).homEquiv _ _).symm (x i))) =
      Stacks.Hilbert.abelClass (Stacks.Hilbert.familyOfPoints (Over.mk (pullback.snd f g)) T x) := by
  set Z := Stacks.Hilbert.familyOfPoints (Over.mk f) ((Over.map g).obj T)
    fun i => ((Over.mapPullbackAdj g).homEquiv _ _).symm (x i) with hZ
  have hE : Stacks.Divisors.IsEffectiveCartierDivisor Z.ideal :=
    Stacks.Hilbert.HilbertFamily.isEffectiveCartierDivisor Z
  haveI : Stacks.Divisors.IsPullbackDefined (bcPaste (IsPullback.of_hasPullback f g) T).hom
      Z.ideal :=
    Stacks.Divisors.isPullbackDefined_of_flat _ _ hE
  unfold Stacks.Hilbert.abelClass
  rw [Stacks.Divisors.schemePullbackClass_picardClass]
  congr 1
  rw [Stacks.Hilbert.familyOfPoints_ideal, Stacks.Hilbert.familyOfPoints_ideal,
    Stacks.IdealSheaf.comap_prod]
  exact Finset.prod_congr rfl fun i _ => (pointIdeal_bcPaste f g T (x i)).symm

/-- Normalisation along the sections is compatible with the comparison isomorphism. -/
theorem schemePullbackClass_normalize_bcPaste (T : Over (Spec (.of F)))
    (c : Stacks.Picard.ofScheme (bc f ((Over.map g).obj T))) :
    Stacks.Picard.schemePullbackClass (bcPaste (IsPullback.of_hasPullback f g) T).hom
        (normalize f σ hσ ((Over.map g).obj T) c) =
      normalize (pullback.snd f g) (baseSection f σ hσ g) (baseSection_snd f σ hσ g) T
        (Stacks.Picard.schemePullbackClass (bcPaste (IsPullback.of_hasPullback f g) T).hom c) := by
  unfold Stacks.RigidifiedPicard.normalize
  rw [schemePullbackClass_sub', Stacks.Picard.schemePullbackClass_comp,
    Stacks.Picard.schemePullbackClass_comp, Stacks.Picard.schemePullbackClass_comp,
    Stacks.Picard.schemePullbackClass_comp]
  congr 2
  rw [bcPaste_hom_snd, Category.assoc,
    bcSection_bcPaste (IsPullback.of_hasPullback f g) σ hσ _ _ (baseSection_fst f σ hσ g) T]

/-- The section point corresponds to the section point under the adjunction. -/
theorem homEquiv_symm_sectionPoint (T : Over (Spec (.of F))) :
    ((Over.mapPullbackAdj g).homEquiv _ _).symm
        (sectionPoint (pullback.snd f g) (baseSection f σ hσ g) (baseSection_snd f σ hσ g) T) =
      sectionPoint f σ hσ ((Over.map g).obj T) := by
  ext
  simp [Over.mapPullbackAdj, Category.assoc]

/-- **The Abel–Jacobi morphism commutes with base change of the ground field.** -/
theorem abelJacobi_baseChange :
    abelJacobi (pullback.snd f g) hdim' (baseSection f σ hσ g) (baseSection_snd f σ hσ g)
        (jacobianBaseChange f hdim σ hσ e g hdim') =
      (Over.pullback g).map (abelJacobi f hdim σ hσ e) := by
  refine representedClass_injective (pullback.snd f g) hdim' (baseSection f σ hσ g)
    (baseSection_snd f σ hσ g) (jacobianBaseChange f hdim σ hσ e g hdim')
    (Over.mk (pullback.snd f g)) ?_
  have hL := representedClass_comp_abelJacobi (pullback.snd f g) hdim' (baseSection f σ hσ g)
    (baseSection_snd f σ hσ g) (jacobianBaseChange f hdim σ hσ e g hdim')
    (𝟙 (Over.mk (pullback.snd f g)))
  rw [Category.id_comp] at hL
  have hR := representedClass_jacobianBaseChange f hdim σ hσ e g hdim'
    (T := Over.mk (pullback.snd f g)) ((Over.pullback g).map (abelJacobi f hdim σ hσ e))
  refine hL.trans (Eq.trans ?_ hR.symm)
  have hε : ((Over.mapPullbackAdj g).homEquiv (Over.mk (pullback.snd f g)) J.X).symm
      ((Over.pullback g).map (abelJacobi f hdim σ hσ e)) =
      ((Over.mapPullbackAdj g).homEquiv (Over.mk (pullback.snd f g)) (Over.mk f)).symm
        (𝟙 (Over.mk (pullback.snd f g))) ≫ abelJacobi f hdim σ hσ e := by
    have h := (Over.mapPullbackAdj g).homEquiv_naturality_right_symm
      (𝟙 (Over.mk (pullback.snd f g))) (abelJacobi f hdim σ hσ e)
    rwa [Category.id_comp] at h
  rw [hε, representedClass_comp_abelJacobi, schemePullbackClass_normalize_bcPaste,
    schemePullbackClass_sub', ← homEquiv_symm_sectionPoint f σ hσ g,
    schemePullbackClass_abelClass_bcPaste f g _ (fun _ : Fin 1 => 𝟙 _),
    schemePullbackClass_abelClass_bcPaste f g _
      (fun _ : Fin 1 => sectionPoint (pullback.snd f g) (baseSection f σ hσ g)
        (baseSection_snd f σ hσ g) (Over.mk (pullback.snd f g)))]

end Transport

end Compare

end General


end KLOS.AV

end
