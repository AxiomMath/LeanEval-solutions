module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueWE
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueWEAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueWE2Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWEExt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWESch

set_option maxSynthPendingDepth 3

/-!
# `relWeil` for the test ring over an algebraically closed field
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron KLOS.Neron.Spec.G KLOS.Descent.WE KLOS.Descent.G.WE KLOS.Descent.G

open KLOS.Neron.Spec (PtsAt)

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- **Partial-map form of the closed case**: every partial map `Spec S ⇢ J` over `Spec A'`
(`S = testRing (k := k) (Ab := Ab) K Rr`, `K` algebraically closed) extends to a morphism. -/
theorem exists_hom_closed {J : Over (Spec (CommRingCat.of Ab))}
    [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] (K : Type u) [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.Smooth K (K ⊗[k] Ab)] [WE2.DimLE1 k Ab] (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr]
    [Algebra.Smooth K Rr] [Algebra.IsGeometricallyIntegral K Rr]
    [IsDomain (testRing (k := k) (Ab := Ab) K Rr)]
    (f' : (Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))).PartialMap J.left)
    (hf' : f'.hom ≫ J.hom = f'.domain.ι ≫
      Spec.map (CommRingCat.ofHom (psiS (k := k) (Ab := Ab) K Rr))) :
    ∃ φ : Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr)) ⟶ J.left,
      φ ≫ J.hom = Spec.map (CommRingCat.ofHom (psiS (k := k) (Ab := Ab) K Rr)) ∧ f'.domain.ι ≫ φ = f'.hom := by
  classical
  haveI := isDomain_base (k := k) (Ab := Ab) K Rr
  haveI := smooth_testRing (k := k) (Ab := Ab) K Rr
  haveI := smooth_testRing_base (k := k) (Ab := Ab) K Rr
  haveI := isDomain_testRing_sq (k := k) (Ab := Ab) K Rr
  haveI := smooth_testRing_sq (k := k) (Ab := Ab) K Rr
  obtain ⟨h1, h2, h3, h4⟩ := specOver_facts K (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)
  obtain ⟨h5, h6, h7⟩ := relSq_facts K (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)
  let B := K ⊗[k] Ab
  let S := testRing (k := k) (Ab := Ab) K Rr
  let β : CommRingCat.of B ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap B S)
  let g : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of Ab) :=
    Spec.map (CommRingCat.ofHom (incA (k := k) (Ab := Ab) K))
  let Acal : Over (Spec (CommRingCat.of B)) := (Over.pullback g).obj J
  haveI : IsProper Acal.hom := inferInstanceAs (IsProper (pullback.snd J.hom g))
  haveI : LocallyOfFinitePresentation Acal.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.hom g))
  haveI : LocallyOfFiniteType Acal.hom := inferInstance
  have hψ : Spec.map (CommRingCat.ofHom (psiS (k := k) (Ab := Ab) K Rr)) = Spec.map β ≫ g := by
    simp only [g, β, ← Spec.map_comp]
    rfl
  let fA : (Over.mk (Spec.map β) : Over (Spec (CommRingCat.of B))).left.PartialMap Acal.left :=
    ⟨f'.domain, f'.dense_domain, pullback.lift f'.hom (f'.domain.ι ≫ Spec.map β)
      (by rw [hf', hψ]; simp)⟩
  haveI : fA.IsOver (Spec (CommRingCat.of B)) :=
    ⟨pullback.lift_snd _ _ _⟩
  obtain ⟨φ, hφ⟩ := weil_rel_closed (specOver B S) Acal h4 h7
    (fun U hU hZ hne => exists_sections_testRing (k := k) (Ab := Ab) K Rr U hU hZ hne) fA
  refine ⟨φ.left ≫ pullback.fst J.hom g, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hs0 : φ.left ≫ pullback.snd J.hom g = Spec.map β := Over.w φ
    change (φ.left ≫ pullback.snd J.hom g) ≫ g = _
    rw [hs0, hψ]
  · rw [← Category.assoc]
    change (f'.domain.ι ≫ φ.left) ≫ pullback.fst J.hom g = f'.hom
    rw [hφ]
    exact pullback.lift_fst _ _ _

/-- **`relWeil` for `S = testRing (k := k) (Ab := Ab) K Rr`, `K` algebraically closed.** -/
theorem relWeil_testRing_closed {J : Over (Spec (CommRingCat.of Ab))}
    [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] (K : Type u) [Field K] [IsAlgClosed K]
    [Algebra k K] [Algebra.Smooth K (K ⊗[k] Ab)] [WE2.DimLE1 k Ab] (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr]
    [Algebra.Smooth K Rr] [Algebra.IsGeometricallyIntegral K Rr] [IsDomain (testRing (k := k) (Ab := Ab) K Rr)]
    (t : PtsAt J ((algebraMap (testRing (k := k) (Ab := Ab) K Rr)
      (FractionRing (testRing (k := k) (Ab := Ab) K Rr))).comp (psiS (k := k) (Ab := Ab) K Rr))) :
    ∃ s : PtsAt J (psiS (k := k) (Ab := Ab) K Rr),
      PtsAt.map J (algebraMap _ (FractionRing (testRing (k := k) (Ab := Ab) K Rr))) rfl s = t := by
  classical
  haveI := isDomain_base (k := k) (Ab := Ab) K Rr
  haveI := smooth_testRing (k := k) (Ab := Ab) K Rr
  haveI := smooth_testRing_base (k := k) (Ab := Ab) K Rr
  haveI := isDomain_testRing_sq (k := k) (Ab := Ab) K Rr
  haveI := smooth_testRing_sq (k := k) (Ab := Ab) K Rr
  obtain ⟨h1, h2, h3, h4⟩ := specOver_facts K (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)
  obtain ⟨h5, h6, h7⟩ := relSq_facts K (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr)
  let B := K ⊗[k] Ab
  let S := testRing (k := k) (Ab := Ab) K Rr
  let β : CommRingCat.of B ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap B S)
  let g : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of Ab) :=
    Spec.map (CommRingCat.ofHom (incA (k := k) (Ab := Ab) K))
  let Acal : Over (Spec (CommRingCat.of B)) := (Over.pullback g).obj J
  haveI : IsProper Acal.hom := inferInstanceAs (IsProper (pullback.snd J.hom g))
  haveI : LocallyOfFinitePresentation Acal.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.hom g))
  haveI : LocallyOfFiniteType Acal.hom := inferInstance
  have H : ∀ f' : (Over.mk (Spec.map β) : Over (Spec (CommRingCat.of B))).left.PartialMap Acal.left,
      f'.IsOver (Spec (CommRingCat.of B)) →
      ∃ φ : (Over.mk (Spec.map β) : Over (Spec (CommRingCat.of B))) ⟶ Acal,
        f'.domain.ι ≫ φ.left = f'.hom := fun f' hf' =>
    weil_rel_closed (specOver B S) Acal h4 h7
      (fun U hU hZ hne => exists_sections_testRing (k := k) (Ab := Ab) K Rr U hU hZ hne) f'
  let ι := algebraMap S (FractionRing S)
  have hψ : psiS (k := k) (Ab := Ab) K Rr = (algebraMap B S).comp (incA (k := k) (Ab := Ab) K) := rfl
  have hw : t.left ≫ J.hom = Spec.map (CommRingCat.ofHom ((ι.comp (algebraMap B S)).comp
      (incA (k := k) (Ab := Ab) K))) := by
    have := Over.w t
    simpa [hψ, RingHom.comp_assoc] using this
  have hcomm : t.left ≫ J.hom = (Spec.map (CommRingCat.ofHom ι) ≫ Spec.map β) ≫ g := by
    rw [hw]
    simp only [g, β, ← Spec.map_comp]
    rfl
  let t0 : Spec (CommRingCat.of (FractionRing S)) ⟶ Acal.left :=
    pullback.lift t.left (Spec.map (CommRingCat.ofHom ι) ≫ Spec.map β) hcomm
  obtain ⟨s0, hs0, hs0'⟩ := exists_extend_generic β Acal H t0 (pullback.lift_snd _ _ _)
  have hs : (s0 ≫ pullback.fst J.hom g) ≫ J.hom =
      Spec.map (CommRingCat.ofHom (psiS (k := k) (Ab := Ab) K Rr)) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hs0'' : s0 ≫ pullback.snd J.hom g = Spec.map β := hs0
    change (s0 ≫ pullback.snd J.hom g) ≫ g = _
    rw [hs0'']
    simp only [g, β, ← Spec.map_comp]
    rfl
  refine ⟨Over.homMk (s0 ≫ pullback.fst J.hom g) hs, ?_⟩
  apply Over.OverMorphism.ext
  show Spec.map (CommRingCat.ofHom ι) ≫ s0 ≫ pullback.fst J.hom g = t.left
  rw [← Category.assoc, hs0']
  exact pullback.lift_fst _ _ _

end KLOS.Descent.G

end
