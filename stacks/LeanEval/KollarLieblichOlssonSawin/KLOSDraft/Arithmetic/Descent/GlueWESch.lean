module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWEClose
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible

set_option maxSynthPendingDepth 3

/-!
# Scheme-level facts for `Spec S → Spec B`, `S` smooth over a field `K`
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

universe u

namespace KLOS.Descent.WE

section

variable (K B S : Type u) [Field K] [CommRing B] [CommRing S] [Algebra K B] [Algebra K S]
  [Algebra B S] [IsScalarTower K B S]

/-- `Spec S → Spec B` as an object over `Spec B`. -/
abbrev specOver : Over (Spec (CommRingCat.of B)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap B S)))

theorem smooth_specMap [Algebra.Smooth K S] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap K S))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap).mpr inferInstance

theorem isNoetherianRing_of_smooth [Algebra.Smooth K S] : IsNoetherianRing S := by
  haveI : Algebra.FiniteType K S := inferInstance
  exact Algebra.FiniteType.isNoetherianRing K S

theorem specOver_facts [IsDomain S] [Algebra.Smooth K S] :
    IsIntegral (specOver B S).left ∧ IsNoetherian (specOver B S).left ∧
      IsSeparated (specOver B S).hom ∧ IsRegular (specOver B S).left := by
  haveI := isNoetherianRing_of_smooth K S
  refine ⟨inferInstanceAs (IsIntegral (Spec (CommRingCat.of S))),
    inferInstanceAs (IsNoetherian (Spec (CommRingCat.of S))),
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap B S)))), ?_⟩
  haveI := smooth_specMap K S
  exact isRegular_of_smooth_over_field (Spec.map (CommRingCat.ofHom (algebraMap K S)))

theorem relSq_facts [IsDomain (S ⊗[B] S)] [Algebra.Smooth K (S ⊗[B] S)] :
    IsIntegral (dP (specOver B S)) ∧ IsNoetherian (dP (specOver B S)) ∧
      ∀ p : dP (specOver B S), UniqueFactorizationMonoid ((dP (specOver B S)).presheaf.stalk p) := by
  let e : dP (specOver B S) ≅ Spec (CommRingCat.of (S ⊗[B] S)) :=
    pullbackSpecIso (CommRingCat.of B) (CommRingCat.of S) (CommRingCat.of S)
  haveI := isNoetherianRing_of_smooth K (S ⊗[B] S)
  haveI : Nonempty (dP (specOver B S)) :=
    ⟨e.inv (Classical.arbitrary (Spec (CommRingCat.of (S ⊗[B] S))))⟩
  haveI : IsIntegral (dP (specOver B S)) := isIntegral_of_isOpenImmersion e.hom
  let fK : dP (specOver B S) ⟶ Spec (CommRingCat.of K) :=
    e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (S ⊗[B] S)))
  haveI : Smooth fK := by
    haveI := smooth_specMap K (S ⊗[B] S)
    infer_instance
  haveI : IsLocallyNoetherian (dP (specOver B S)) := LocallyOfFiniteType.isLocallyNoetherian fK
  haveI : CompactSpace (dP (specOver B S)) := QuasiCompact.compactSpace_of_compactSpace fK
  exact ⟨inferInstance, AlgebraicGeometry.IsNoetherian.mk,
    fun p => uniqueFactorizationMonoid_stalk_of_smooth fK p⟩

end

end KLOS.Descent.WE

end
