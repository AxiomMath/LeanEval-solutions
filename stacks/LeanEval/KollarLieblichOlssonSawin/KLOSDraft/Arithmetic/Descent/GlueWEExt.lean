module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueWEClose
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GenericFibre

set_option maxSynthPendingDepth 3

/-!
# From a rational point over the fraction field to a partial map

If a Weil-type extension property `H` holds for partial maps `Spec S ⇢ A` over `Spec R`, then
every morphism `Spec (Frac S) → A` over `Spec R` extends to `Spec S`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.WE

theorem exists_extend_generic {R : CommRingCat.{u}} {S : Type u} [CommRing S] [IsDomain S]
    (β : R ⟶ CommRingCat.of S) (A : Over (Spec R)) [LocallyOfFiniteType A.hom]
    (H : ∀ f : (Over.mk (Spec.map β) : Over (Spec R)).left.PartialMap A.left,
      f.IsOver (Spec R) →
      ∃ φ : (Over.mk (Spec.map β) : Over (Spec R)) ⟶ A, f.domain.ι ≫ φ.left = f.hom)
    (t : Spec (CommRingCat.of (FractionRing S)) ⟶ A.left)
    (ht : t ≫ A.hom = Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) ≫
      Spec.map β) :
    ∃ s : Spec (CommRingCat.of S) ⟶ A.left, s ≫ A.hom = Spec.map β ∧
      Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) ≫ s = t := by
  obtain ⟨e, he, hfac⟩ := KLOS.Neron.Spec.GenericFibre.exists_iso_spec_stalk
    (U := Spec (CommRingCat.of S)) (CommRingCat.of S) (𝟙 _)
  haveI := he
  have hfac' : e ≫ (Spec (CommRingCat.of S)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of S))) =
      Spec.map (CommRingCat.ofHom (algebraMap S (FractionRing S))) := by
    simpa using hfac
  have hσ : (inv e ≫ t) ≫ A.hom = (Spec (CommRingCat.of S)).fromSpecStalk
      (genericPoint (Spec (CommRingCat.of S))) ≫ Spec.map β := by
    rw [Category.assoc, ht, ← hfac', Category.assoc, IsIso.inv_hom_id_assoc]
  let f := Scheme.PartialMap.ofFromSpecStalk (Spec.map β) A.hom
    (x := genericPoint (Spec (CommRingCat.of S))) (inv e ≫ t) hσ
  have hη := Scheme.PartialMap.mem_domain_ofFromSpecStalk (Spec.map β) A.hom
    (x := genericPoint (Spec (CommRingCat.of S))) (inv e ≫ t) hσ
  have hfo : f.hom ≫ A.hom = f.domain.ι ≫ Spec.map β := by
    simpa using Scheme.PartialMap.ofFromSpecStalk_comp (Spec.map β) A.hom
      (x := genericPoint (Spec (CommRingCat.of S))) (inv e ≫ t) hσ
  have hfs : f.domain.fromSpecStalkOfMem _ hη ≫ f.hom = inv e ≫ t :=
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk (Spec.map β) A.hom
      (x := genericPoint (Spec (CommRingCat.of S))) (inv e ≫ t) hσ
  obtain ⟨φ, hφ⟩ := H f ⟨hfo⟩
  refine ⟨φ.left, Over.w φ, ?_⟩
  rw [← hfac', Category.assoc, ← Scheme.Opens.fromSpecStalkOfMem_ι f.domain _ hη,
    Category.assoc, hφ, hfs]
  simp

end KLOS.Descent.WE

end
