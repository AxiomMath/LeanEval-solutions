module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
public import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

set_option maxSynthPendingDepth 3

/-!
# (C5a) Abstract closed-image lemma

`K` algebraically closed, `V = Spec Rr` of finite type, `B` proper over `K`, `Z ⊆ V ×_K B` closed.
If `Z` has a `K`-point over every `ρ` in a dense set `S` of `K`-points of `V`, then it has one over
every `K`-point of `V`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory

universe u

namespace KLOS.Descent

theorem closedImage {K : Type u} [Field K] [IsAlgClosed K]
    (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr] [Algebra.FiniteType K Rr]
    (B : Over (Spec (CommRingCat.of K))) [IsProper B.hom] [LocallyOfFiniteType B.hom]
    (Z : Set ((Over.mk (specStruct K Rr) ⊗ B).left)) (hZ : IsClosed Z)
    (S : Set (Rr →ₐ[K] K)) (hS : ∀ f : Rr, f ≠ 0 → ∃ ρ ∈ S, ρ f ≠ 0)
    (hpt : ∀ ρ ∈ S, ∃ b : constPts B K,
      Set.range (lift (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr)))) b).left ⊆ Z) :
    ∀ ρ : Rr →ₐ[K] K, ∃ b : constPts B K,
      Set.range (lift (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr)))) b).left ⊆ Z := by
  classical
  have hsft : LocallyOfFiniteType (specStruct K Rr) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (by
        have h := ‹Algebra.FiniteType K Rr›
        change RingHom.FiniteType (algebraMap K Rr)
        rw [RingHom.FiniteType]
        have e : (algebraMap K Rr).toAlgebra = (inferInstance : Algebra K Rr) :=
          Algebra.algebra_ext _ _ (fun _ => rfl)
        rw [e]
        exact h)
  have hBft : LocallyOfFiniteType B.hom := inferInstance
  haveI : LocallyOfFiniteType (pullback.fst (specStruct K Rr) B.hom ≫ specStruct K Rr) := by
    rw [pullback.condition]; infer_instance
  have hclosed : IsClosedMap (pullback.fst (specStruct K Rr) B.hom).base :=
    (pullback.fst (specStruct K Rr) B.hom).isClosedMap
  have himg : IsClosed ((pullback.fst (specStruct K Rr) B.hom).base '' Z) := hclosed Z hZ
  have hxρ : ∀ ρ : Rr →ₐ[K] K,
      Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ specStruct K Rr = 𝟙 _ := by
    intro ρ
    rw [specStruct, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  have hxD : ∀ (ρ : Rr →ₐ[K] K) (f : Rr), ρ f ≠ 0 →
      (Spec.map (CommRingCat.ofHom ρ.toRingHom)).base (IsLocalRing.closedPoint K) ∈
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum Rr)) := by
    intro ρ f hf
    show f ∉ Ideal.comap ρ.toRingHom (IsLocalRing.maximalIdeal K)
    intro h
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero] at h
    exact h hf
  have hfst : ∀ (ρ : Rr →ₐ[K] K) (b : constPts B K),
      (lift (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr)))) b).left ≫
        pullback.fst (specStruct K Rr) B.hom = Spec.map (CommRingCat.ofHom ρ.toRingHom) := by
    intro ρ b
    simp [constPtsMap]
    all_goals (exact pullback.lift_fst _ _ _)
  have hpt_closed : ∀ ρ : Rr →ₐ[K] K,
      IsClosed ({(Spec.map (CommRingCat.ofHom ρ.toRingHom)).base (IsLocalRing.closedPoint K)} :
        Set (Spec (CommRingCat.of Rr))) := by
    intro ρ
    exact (pointEquivClosedPoint (specStruct K Rr)
      ⟨Spec.map (CommRingCat.ofHom ρ.toRingHom), hxρ ρ⟩).2
  have hx : ∀ ρ : Rr →ₐ[K] K, ∃ w ∈ Z, (pullback.fst (specStruct K Rr) B.hom).base w =
      (Spec.map (CommRingCat.ofHom ρ.toRingHom)).base (IsLocalRing.closedPoint K) := by
    intro ρ
    have hall : ∀ y, y ∈ (pullback.fst (specStruct K Rr) B.hom).base '' Z := by
      intro y
      by_contra hy
      obtain ⟨_, ⟨f, rfl⟩, hyf, hfsub⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy himg.isOpen_compl
      have hf0 : f ≠ 0 := by
        rintro rfl
        exact hyf (by simp)
      obtain ⟨ρ, hρS, hρf⟩ := hS f hf0
      obtain ⟨b, hb⟩ := hpt ρ hρS
      have hw : (lift (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr)))) b).left
          (IsLocalRing.closedPoint K) ∈ Z := hb ⟨_, rfl⟩
      have := hfsub (hxD ρ f hρf)
      refine this ⟨_, hw, ?_⟩
      exact Eq.trans (Scheme.Hom.comp_apply _ _ _).symm
        (congrArg (fun m : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of Rr) =>
          m (IsLocalRing.closedPoint K)) (hfst ρ b))
    obtain ⟨w, hw, hwy⟩ := hall ((Spec.map (CommRingCat.ofHom ρ.toRingHom)).base
      (IsLocalRing.closedPoint K))
    exact ⟨w, hw, hwy⟩
  intro ρ
  obtain ⟨z, hzZ, hzp⟩ := hx ρ
  have hF : IsClosed (Z ∩ (pullback.fst (specStruct K Rr) B.hom).base ⁻¹'
      {(Spec.map (CommRingCat.ofHom ρ.toRingHom)).base (IsLocalRing.closedPoint K)}) :=
    hZ.inter ((hpt_closed ρ).preimage (pullback.fst (specStruct K Rr) B.hom).continuous)
  haveI : JacobsonSpace (pullback (specStruct K Rr) B.hom : Scheme) :=
    LocallyOfFiniteType.jacobsonSpace (pullback.fst (specStruct K Rr) B.hom ≫ specStruct K Rr)
  obtain ⟨n, hnF, hncl⟩ := (jacobsonSpace_iff_locallyClosed.mp ‹_›) _ (⟨z, hzZ, hzp⟩ : (Z ∩ _).Nonempty) hF.isLocallyClosed
  replace hncl : IsClosed {n} := hncl
  let ι := pointOfClosedPoint (pullback.fst (specStruct K Rr) B.hom ≫ specStruct K Rr) n hncl
  have hι : ι ≫ pullback.fst (specStruct K Rr) B.hom ≫ specStruct K Rr = 𝟙 _ :=
    pointOfClosedPoint_comp _ _ _
  have hιn : ∀ a, ι a = n := fun a => pointOfClosedPoint_apply _ _ _ a
  have hKK : specStruct K K = 𝟙 _ := by
    rw [specStruct, ← Spec.map_id]
    congr 1
  let b : constPts B K := Over.homMk (ι ≫ pullback.snd (specStruct K Rr) B.hom) (by
    simp only [Over.mk_hom, hKK]
    rw [Category.assoc, ← pullback.condition]
    exact hι)
  refine ⟨b, ?_⟩
  have hlift : (lift (constPtsMap ρ (𝟙 (Over.mk (specStruct K Rr)))) b).left = ι := by
    apply pullback.hom_ext
    · refine (hfst ρ b).trans ?_
      refine ext_of_apply_closedPoint_eq (specStruct K Rr) (hxρ ρ) (by
        rw [Category.assoc]; exact hι) ?_
      exact (Set.mem_singleton_iff.mp hnF.2).symm.trans
        (congrArg (pullback.fst (specStruct K Rr) B.hom) (hιn _).symm)
    · simp only [Over.lift_left, pullback.lift_snd]
      rfl
  rw [hlift]
  rintro _ ⟨a, rfl⟩
  rw [hιn]
  exact hnF.1

end KLOS.Descent

end
