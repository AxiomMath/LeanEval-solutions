module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas on residue field maps (for `GeomFibre`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Chow.N1

theorem bijective_residueFieldMap_of_isPreimmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [hpre : IsPreimmersion f] (w : X) : Function.Bijective (f.residueFieldMap w) := by
  refine ⟨(Scheme.Hom.residueFieldMap f w).hom.injective, ?_⟩
  intro u
  obtain ⟨t, rfl⟩ : ∃ t, (Scheme.residue _ w).hom t = u :=
    IsLocalRing.residue_surjective u
  obtain ⟨t', rfl⟩ := hpre.stalkMap_surjective w t
  refine ⟨(Scheme.residue _ (f w)).hom t', ?_⟩
  have := Scheme.residue_residueFieldMap f w
  exact congrArg (fun g => g.hom t') this

theorem isMaximal_of_surj {E A : Type u} [Field E] [CommRing A] (φ : E →+* A) (q : Ideal A)
    [q.IsPrime] (h : ∀ r : A, ∃ e : E, r - φ e ∈ q) : q.IsMaximal := by
  have : Function.Surjective ((Ideal.Quotient.mk q).comp φ) := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨e, he⟩ := h r
    exact ⟨e, by simpa [sub_eq_zero, Ideal.Quotient.eq] using (Ideal.Quotient.eq.2 he).symm⟩
  apply Ideal.Quotient.maximal_of_isField
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {y} hy => ?_⟩
  obtain ⟨e, rfl⟩ := this y
  have he : e ≠ 0 := fun h0 => hy (by simp [h0])
  exact ⟨(Ideal.Quotient.mk q) (φ e⁻¹), by
    change (Ideal.Quotient.mk q) (φ e) * (Ideal.Quotient.mk q) (φ e⁻¹) = 1
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ he]; simp⟩

theorem surjective_residueFieldMap_specMap {E A : Type u} [Field E] [CommRing A] (φ : E →+* A)
    (q : Spec (CommRingCat.of A))
    (h : ∀ r : A, ∃ e : E, r - φ e ∈ q.asIdeal) :
    Function.Surjective ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap q) := by
  haveI : q.asIdeal.IsPrime := PrimeSpectrum.isPrime (R := A) q
  haveI : q.asIdeal.IsMaximal := isMaximal_of_surj φ q.asIdeal h
  intro a
  set a' := (Scheme.Spec.residueFieldIso (CommRingCat.of A) q).hom a
  obtain ⟨r, hr⟩ := Ideal.algebraMap_residueField_surjective q.asIdeal a'
  obtain ⟨e, he⟩ := h r
  have h1 : algebraMap A q.asIdeal.ResidueField r = algebraMap A q.asIdeal.ResidueField (φ e) := by
    rw [← sub_eq_zero, ← map_sub]; exact Ideal.algebraMap_residueField_eq_zero.2 he
  have key : ∀ x : A, (Scheme.Spec.residueFieldIso (CommRingCat.of A) q).inv
      (algebraMap A q.asIdeal.ResidueField x) =
      (Spec (CommRingCat.of A)).Γevaluation q ((Scheme.ΓSpecIso (CommRingCat.of A)).inv x) := by
    intro x
    exact congrArg (fun g => g.hom x) (Scheme.Spec.algebraMap_residueFieldIso_inv (CommRingCat.of A) q)
  refine ⟨(Spec (CommRingCat.of E)).Γevaluation _ ((Scheme.ΓSpecIso (CommRingCat.of E)).inv e), ?_⟩
  rw [Scheme.Γevaluation_naturality_apply]
  have hnat : (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (CommRingCat.of E)).inv e) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv (φ e) :=
    (congrArg (fun ψ => ψ.hom e) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm
  rw [hnat, ← key, ← h1, hr]
  exact (Scheme.Spec.residueFieldIso (CommRingCat.of A) q).hom_inv_id_apply a

end KLOS.Chow.N1

end
