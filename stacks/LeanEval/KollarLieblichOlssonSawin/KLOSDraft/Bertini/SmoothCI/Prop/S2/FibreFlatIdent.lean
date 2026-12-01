module

public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.LinearCombination.Lemmas

set_option maxSynthPendingDepth 3

/-!
# Scratch
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2.FibreFlatIdent

theorem flat_of_localization {D T A B : Type*} [CommRing D] [CommRing T] [Algebra D T]
    [CommRing A] [CommRing B] (Q : Ideal T) [Q.IsPrime]
    [Algebra D A] [IsLocalization.AtPrime A (Q.under D)] [Algebra A B] [Algebra D B]
    [IsScalarTower D A B] [Algebra T B] [IsScalarTower D T B] [IsLocalization.AtPrime B Q]
    [Module.Flat D B] : Module.Flat A B := by
  have : IsLocalizedModule (Q.under D).primeCompl (LinearMap.id : B →ₗ[D] B) :=
    isLocalizedModule_id (Q.under D).primeCompl B A
  exact Module.Flat.of_isLocalizedModule A (Q.under D).primeCompl (LinearMap.id : B →ₗ[D] B)

theorem exists_ringEquiv_localization_quotient {T R B : Type*} [CommRing T] [CommRing R]
    [CommRing B] [Algebra T B] (φ : T →+* R) (hs : Function.Surjective φ) (P : Ideal R)
    [P.IsPrime] [IsLocalization.AtPrime B (P.comap φ)] :
    Nonempty (Localization.AtPrime P ≃+* B ⧸ Ideal.map (algebraMap T B) (RingHom.ker φ)) := by
  set K := RingHom.ker φ
  set I := Ideal.map (algebraMap T B) K
  set Q := P.comap φ
  have hKQ : K ≤ Q := fun x hx => by
    show φ x ∈ P
    rw [show φ x = 0 from hx]; exact P.zero_mem
  have hK : ∀ x ∈ K, (Ideal.Quotient.mk I) (algebraMap T B x) = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
  let π : T →+* B ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap T B)
  let ψ : R →+* B ⧸ I :=
    (Ideal.Quotient.lift K π hK).comp (RingHom.quotientKerEquivOfSurjective hs).symm
  have hψ : ∀ t, ψ (φ t) = π t := fun t => by
    show Ideal.Quotient.lift K π hK ((RingHom.quotientKerEquivOfSurjective hs).symm (φ t)) = _
    rw [show (RingHom.quotientKerEquivOfSurjective hs).symm (φ t) = Ideal.Quotient.mk K t from
      (RingHom.quotientKerEquivOfSurjective hs).symm_apply_eq.mpr rfl]
    rfl
  letI : Algebra R (B ⧸ I) := ψ.toAlgebra
  haveI : IsLocalization P.primeCompl (B ⧸ I) := by
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · obtain ⟨t, ht⟩ := hs y.1
      have htQ : t ∈ Q.primeCompl := fun h => y.2 (ht ▸ h)
      rw [RingHom.algebraMap_toAlgebra, ← ht, hψ]
      exact (IsLocalization.map_units B (⟨t, htQ⟩ : Q.primeCompl)).map (Ideal.Quotient.mk I)
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨t, s, rfl⟩ := IsLocalization.exists_mk'_eq Q.primeCompl b
      refine ⟨(φ t, ⟨φ s, fun h => s.2 h⟩), ?_⟩
      simp only [RingHom.algebraMap_toAlgebra, hψ, π, RingHom.comp_apply]
      rw [← map_mul, IsLocalization.mk'_spec]
    · obtain ⟨t1, rfl⟩ := hs x
      obtain ⟨t2, rfl⟩ := hs y
      simp only [RingHom.algebraMap_toAlgebra, hψ, π, RingHom.comp_apply] at hxy
      have h0 : algebraMap T B (t1 - t2) ∈ I := by
        rw [map_sub]; exact Ideal.Quotient.eq.mp hxy
      obtain ⟨⟨k, c⟩, hkc⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl B).mp h0
      rw [← map_mul] at hkc
      obtain ⟨d, hd⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hkc
      refine ⟨⟨φ (↑d * ↑c), (d * c).2⟩, ?_⟩
      have hk0 : φ (k : T) = 0 := RingHom.mem_ker.mp k.2
      have h1 : φ ↑d * ((φ t1 - φ t2) * φ ↑c) = 0 := by
        have := congrArg φ hd
        simpa [map_mul, map_sub, hk0] using this
      show φ (↑d * ↑c) * φ t1 = φ (↑d * ↑c) * φ t2
      rw [map_mul]
      linear_combination h1
  exact ⟨(IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (B ⧸ I)).toRingEquiv⟩

end KLOS.Bertini.SmoothCI.S2.FibreFlatIdent

end
