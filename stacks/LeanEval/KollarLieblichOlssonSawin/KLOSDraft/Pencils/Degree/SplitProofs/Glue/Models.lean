module

public import Mathlib.RingTheory.RingHom.Etale
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Glue.EtaleAlg

set_option maxSynthPendingDepth 3

/-!
# Arbitrary models of localizations (glue)
-/

@[expose] public noncomputable section

universe u

namespace KLOS

namespace Split

open Algebra

/-- The map between two models of the localizations away from `h` determined by a compatible ring
map is finite and étale as soon as the canonical one is. -/
theorem finite_etale_of_models {A B Ah Bh : Type u} [CommRing A] [CommRing B] [CommRing Ah]
    [CommRing Bh] [Algebra A B] [Algebra A Ah] [Algebra B Bh] (h : A) [IsLocalization.Away h Ah]
    [IsLocalization.Away (algebraMap A B h) Bh] (ψ : Ah →+* Bh)
    (hψ : ψ.comp (algebraMap A Ah) = (algebraMap B Bh).comp (algebraMap A B))
    (hfin : Module.Finite (Localization.Away h) (Stacks.GenericFiniteEtale.Loc B h))
    (het : Algebra.Etale (Localization.Away h) (Stacks.GenericFiniteEtale.Loc B h)) :
    ψ.Finite ∧ ψ.Etale := by
  classical
  have hpow : Algebra.algebraMapSubmonoid B (Submonoid.powers h) =
      Submonoid.powers (algebraMap A B h) := Submonoid.map_powers _ _
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers h)) Bh := by
    rw [hpow]; infer_instance
  let eA : Localization.Away h ≃ₐ[A] Ah := IsLocalization.algEquiv (Submonoid.powers h) _ _
  let eB : Stacks.GenericFiniteEtale.Loc B h ≃ₐ[B] Bh :=
    IsLocalization.algEquiv (Algebra.algebraMapSubmonoid B (Submonoid.powers h)) _ _
  let c : Localization.Away h →+* Stacks.GenericFiniteEtale.Loc B h :=
    algebraMap (Localization.Away h) (Stacks.GenericFiniteEtale.Loc B h)
  have hψ' : ψ = eB.toRingEquiv.toRingHom.comp (c.comp eA.symm.toRingEquiv.toRingHom) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    ext a
    have h1 : eA.symm (algebraMap A Ah a) = algebraMap A (Localization.Away h) a := by
      rw [AlgEquiv.symm_apply_eq]; exact (eA.commutes a).symm
    have h2 : c (algebraMap A (Localization.Away h) a) =
        algebraMap B (Stacks.GenericFiniteEtale.Loc B h) (algebraMap A B a) := by
      simp only [c]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B]
    have h3 : eB (algebraMap B (Stacks.GenericFiniteEtale.Loc B h) (algebraMap A B a)) =
        algebraMap B Bh (algebraMap A B a) := eB.commutes _
    have := congrArg (fun f => f a) hψ
    simp only [RingHom.comp_apply] at this
    change ψ (algebraMap A Ah a) = eB (c (eA.symm (algebraMap A Ah a)))
    rw [this, h1, h2, h3]
  have hc1 : c.Finite := (RingHom.finite_algebraMap).2 hfin
  have hc2 : c.Etale := (RingHom.etale_algebraMap).2 het
  rw [hψ']
  refine ⟨?_, ?_⟩
  · exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ eB.surjective)
      (hc1.comp (RingHom.Finite.of_surjective _ eA.symm.surjective))
  · have hr : (c.comp eA.symm.toRingEquiv.toRingHom).Etale :=
      RingHom.Etale.respectsIso.right c eA.symm.toRingEquiv hc2
    exact RingHom.Etale.respectsIso.left _ eB.toRingEquiv hr

end Split

end KLOS

end
