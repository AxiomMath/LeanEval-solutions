module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide.ResidueSum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.FiniteScheme.Local

set_option maxSynthPendingDepth 3

/-!
# `dim_k A = Σ_p length(A_p) · [κ(p) : k]` for a finite `k`-algebra `A`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS.CoreProof

variable {k : Type u} [Field k]

theorem finrank_eq_finsum_length_spec (A : CommRingCat.{u}) (φk : k →+* A)
    (hfin : letI := φk.toAlgebra; Module.Finite k A) :
    letI := φk.toAlgebra
    Module.finrank k A = ∑ᶠ p : Spec A,
      (Module.length ((Spec A).presheaf.stalk p) ((Spec A).presheaf.stalk p)).toNat *
        (letI := residueAlgebra (Spec.map (CommRingCat.ofHom φk)) p
         Module.finrank k ((Spec A).residueField p)) := by
  letI := φk.toAlgebra
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  letI hF : Fintype (PrimeSpectrum A) := Fintype.ofFinite (PrimeSpectrum A)
  have key : ∀ p : Spec A,
      (letI := residueAlgebra (Spec.map (CommRingCat.ofHom φk)) p;
        Module.finrank k ((Spec A).residueField p)) =
      Module.finrank k (A ⧸ p.asIdeal) := by
    intro p
    letI := residueAlgebra (Spec.map (CommRingCat.ofHom φk)) p
    haveI : p.asIdeal.IsMaximal := (IsArtinianRing.primeSpectrumEquivMaximalSpectrum p).isMaximal
    let e : (A ⧸ p.asIdeal) ≃+* (Spec A).residueField p :=
      (RingEquiv.ofBijective _ p.asIdeal.bijective_algebraMap_quotient_residueField).trans
        (Scheme.Spec.residueFieldIso A p).symm.commRingCatIsoToRingEquiv
    have he : ∀ c : k, e (algebraMap k (A ⧸ p.asIdeal) c) = algebraMap k _ c := by
      intro c
      have h1 := congrArg (fun g => g.hom (φk c)) (Scheme.Spec.algebraMap_residueFieldIso_inv A p)
      have h2 := congrArg (fun g => g.hom c)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φk))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h1 h2
      change (Scheme.Spec.residueFieldIso A p).inv (algebraMap (A ⧸ p.asIdeal)
        p.asIdeal.ResidueField (Ideal.Quotient.mk _ (φk c))) = (Spec A).residue p
          ((Spec A).presheaf.germ ⊤ p trivial ((Spec.map (CommRingCat.ofHom φk)).appTop
            ((Scheme.ΓSpecIso (.of k)).inv c)))
      rw [← h2, Ideal.algebraMap_quotient_residueField_mk]
      exact h1
    exact (AlgEquiv.ofRingEquiv (f := e) he).toLinearEquiv.finrank_eq.symm
  have loc : ∀ p : PrimeSpectrum A,
      Module.finrank k (Localization.AtPrime p.asIdeal) =
        (Module.length ((Spec A).presheaf.stalk p) ((Spec A).presheaf.stalk p)).toNat *
          Module.finrank k (A ⧸ p.asIdeal) := by
    intro p
    haveI : p.asIdeal.IsMaximal := (IsArtinianRing.primeSpectrumEquivMaximalSpectrum p).isMaximal
    haveI : Module.Finite k (Localization.AtPrime p.asIdeal) :=
      Module.Finite.of_surjective (Algebra.algHom k A (Localization.AtPrime p.asIdeal)).toLinearMap
        (IsArtinianRing.localization_surjective p.asIdeal.primeCompl _)
    rw [finrank_eq_length_mul_finrank_residueField (k := k) (Localization.AtPrime p.asIdeal)]
    congr 1
    · congr 1
      exact (length_self_eq_of_ringEquiv
        (Spec.stalkIso A p).commRingCatIsoToRingEquiv).symm
    · exact (AlgEquiv.ofBijective (IsScalarTower.toAlgHom k (A ⧸ p.asIdeal) p.asIdeal.ResidueField)
        p.asIdeal.bijective_algebraMap_quotient_residueField).toLinearEquiv.finrank_eq.symm
  rw [IsArtinianRing.finrank_eq_sum_primeSpectrum (R := A) (F := k)]
  letI : Fintype (Spec A) := hF
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [loc p, key p]

end KLOS.CoreProof

end
