module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `KLOS.HilbertRatFunc.exists_galois_factorization`
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

/-- A divisor of a monic polynomial over a domain has a unit leading coefficient. -/
theorem isUnit_leadingCoeff_of_dvd_monic {R : Type*} [CommRing R] [IsDomain R] {p q : R[X]}
    (hp : p.Monic) (hq : q ∣ p) : IsUnit q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := hq
  rw [Monic, leadingCoeff_mul] at hp
  exact IsUnit.of_mul_eq_one _ hp

/-- A monic polynomial over a UFD that is squarefree is the product of the finset of its monic
irreducible divisors. -/
theorem exists_monic_factors {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (p : R[X]) (hp : p.Monic) (hsq : Squarefree p) :
    ∃ Γ : Finset R[X], (∀ g ∈ Γ, g.Monic ∧ Irreducible g ∧ g ∣ p) ∧ ∏ g ∈ Γ, g = p ∧
      (∀ g : R[X], g.Monic → Irreducible g → g ∣ p → g ∈ Γ) := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  set s := UniqueFactorizationMonoid.factors p
  let mon : R[X] → R[X] := fun q => q * C (Ring.inverse q.leadingCoeff)
  have hu : ∀ q ∈ s, IsUnit q.leadingCoeff := fun q hq =>
    isUnit_leadingCoeff_of_dvd_monic hp (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
  have hCu : ∀ q ∈ s, IsUnit (C (Ring.inverse q.leadingCoeff)) := fun q hq =>
    (hu q hq).ringInverse.map C
  have hmonic : ∀ q ∈ s, (mon q).Monic := by
    intro q hq
    simp only [mon, Monic, leadingCoeff_mul, leadingCoeff_C]
    exact Ring.mul_inverse_cancel _ (hu q hq)
  have hassoc : ∀ q ∈ s, Associated q (mon q) := fun q hq => associated_mul_unit_right _ _ (hCu q hq)
  set s' := s.map mon
  have hprod : s'.prod = p := by
    have h1 : Associated s'.prod p := by
      refine Associated.trans ?_ (UniqueFactorizationMonoid.factors_prod hp0)
      simp only [s', mon, Multiset.prod_map_mul, Multiset.map_id']
      refine (associated_mul_unit_right _ _ ?_).symm
      exact IsUnit.multisetProd_iff.mpr fun u hu' => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hu'
        exact hCu q hq
    exact eq_of_monic_of_associated (monic_multiset_prod_of_monic _ _ hmonic) hp h1
  have hmem : ∀ g ∈ s', g.Monic ∧ Irreducible g ∧ g ∣ p := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hg
    refine ⟨hmonic q hq, (hassoc q hq).irreducible (UniqueFactorizationMonoid.irreducible_of_factor q hq), ?_⟩
    exact (hassoc q hq).symm.dvd.trans (UniqueFactorizationMonoid.dvd_of_mem_factors hq)
  have hnodup : s'.Nodup := by
    rw [Multiset.nodup_iff_ne_cons_cons]
    intro a t ht
    have ha : a ∈ s' := by rw [ht]; exact Multiset.mem_cons_self _ _
    have : a * a ∣ p := by
      rw [← hprod, ht, Multiset.prod_cons, Multiset.prod_cons, ← mul_assoc]
      exact dvd_mul_right _ _
    exact (hmem a ha).2.1.not_isUnit (hsq a this)
  refine ⟨s'.toFinset, fun g hg => hmem g (Multiset.mem_toFinset.mp hg), ?_, ?_⟩
  · rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
      Multiset.map_id', hprod]
  · intro g hg hirr hdvd
    obtain ⟨q, hq, hgq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hp0 hirr hdvd
    have : g = mon q := eq_of_monic_of_associated hg (hmonic q hq) (hgq.trans (hassoc q hq))
    rw [Multiset.mem_toFinset, this]
    exact Multiset.mem_map_of_mem _ hq

/-- A monic polynomial over a domain whose image over a field (along an injective map) is
squarefree is squarefree. -/
theorem squarefree_of_map {B L : Type*} [CommRing B] [IsDomain B] [Field L] (φ : B →+* L)
    (hφ : Function.Injective φ) (p : B[X]) (hp : p.Monic) (hsq : Squarefree (p.map φ)) :
    Squarefree p := by
  intro q hq
  have h1 : q.map φ * q.map φ ∣ p.map φ := by
    rw [← Polynomial.map_mul]; exact Polynomial.map_dvd φ hq
  have h2 : (q.map φ).natDegree = 0 := natDegree_eq_zero_of_isUnit (hsq _ h1)
  rw [natDegree_map_eq_of_injective hφ] at h2
  rw [eq_C_of_natDegree_eq_zero h2] at hq ⊢
  have h3 : C (q.coeff 0) ∣ p := (dvd_mul_right _ _).trans hq
  have h4 := (C_dvd_iff_dvd_coeff _ _).mp h3 p.natDegree
  rw [← leadingCoeff, hp.leadingCoeff] at h4
  exact (isUnit_of_dvd_one h4).map C

/-- The image in `Ω[t][X]` of a monic irreducible `f ∈ F[t][X]` (characteristic `0`) is
squarefree. -/
theorem squarefree_map_of_irreducible {F Ω : Type*} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    (f : (Polynomial F)[X]) (hm : f.Monic) (hirr : Irreducible f) :
    Squarefree (f.map (mapRingHom (algebraMap F Ω))) := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type _) (_ : Field K) (_ : Algebra F[X] K),
      IsFractionRing F[X] K := ⟨FractionRing F[X], inferInstance, inferInstance, inferInstance⟩
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type _) (_ : Field L) (_ : Algebra (Polynomial Ω) L),
      IsFractionRing (Polynomial Ω) L :=
    ⟨FractionRing (Polynomial Ω), inferInstance, inferInstance, inferInstance⟩
  have hK : Irreducible (f.map (algebraMap F[X] K)) :=
    (hm.irreducible_iff_irreducible_map_fraction_map).mp hirr
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective F[X] K)
  have hsep := hK.separable
  have hg : Function.Injective ((algebraMap (Polynomial Ω) L).comp (mapRingHom (algebraMap F Ω))) :=
    (IsFractionRing.injective (Polynomial Ω) L).comp
      (Polynomial.map_injective _ (algebraMap F Ω).injective)
  obtain ⟨φ, hφ⟩ : ∃ φ : K →+* L, φ.comp (algebraMap F[X] K) =
      (algebraMap (Polynomial Ω) L).comp (mapRingHom (algebraMap F Ω)) :=
    ⟨IsFractionRing.lift hg, RingHom.ext fun x => IsFractionRing.lift_algebraMap hg x⟩
  have hsepL := hsep.map (f := φ)
  have heq : (f.map (algebraMap F[X] K)).map φ =
      (f.map (mapRingHom (algebraMap F Ω))).map (algebraMap (Polynomial Ω) L) := by
    rw [Polynomial.map_map, Polynomial.map_map, hφ]
  rw [heq] at hsepL
  exact squarefree_of_map _ (IsFractionRing.injective (Polynomial Ω) L) _ (hm.map _)
    hsepL.squarefree

/-- Lifting a bivariate polynomial whose coefficients all lie in the range of `φ`. -/
theorem exists_map_eq_of_coeff_mem {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (P : (Polynomial B)[X]) (h : ∀ n m, (P.coeff n).coeff m ∈ Set.range φ) :
    ∃ P0 : (Polynomial A)[X], P0.map (mapRingHom φ) = P := by
  have : P ∈ lifts (mapRingHom φ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have : P.coeff n ∈ lifts φ := (lifts_iff_coeff_lifts _).mpr (h n)
    obtain ⟨q, hq⟩ := (mem_lifts _).mp this
    exact ⟨q, by simpa using hq⟩
  obtain ⟨P0, hP0⟩ := (mem_lifts _).mp this
  exact ⟨P0, hP0⟩

/-- An element of a Galois extension fixed by all automorphisms lies in the base. -/
theorem mem_range_of_forall_fixed {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (x : Ω) (h : ∀ σ : Ω ≃ₐ[F] Ω, σ x = x) : x ∈ Set.range (algebraMap F Ω) := by
  have hx : x ∈ IntermediateField.fixedField (⊥ : IntermediateField F Ω).fixingSubgroup :=
    (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ => h σ
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hx
  exact IntermediateField.mem_bot.mp hx

section Action

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- The action of `σ ∈ Aut(Ω/F)` on `Ω[t][X]` by mapping coefficients. -/
abbrev act (σ : Ω ≃ₐ[F] Ω) (k : (Polynomial Ω)[X]) : (Polynomial Ω)[X] := k.map (mapRingHom (σ : Ω →+* Ω))

theorem act_act (σ τ : Ω ≃ₐ[F] Ω) (k : (Polynomial Ω)[X]) : act σ (act τ k) = act (τ.trans σ) k := by
  simp only [act, Polynomial.map_map, mapRingHom_comp]
  congr 2

theorem act_refl (k : (Polynomial Ω)[X]) : act (AlgEquiv.refl : Ω ≃ₐ[F] Ω) k = k := by
  ext n m
  simp [act, coeff_map]

theorem act_symm_act (σ : Ω ≃ₐ[F] Ω) (k : (Polynomial Ω)[X]) : act σ.symm (act σ k) = k := by
  rw [act_act, AlgEquiv.self_trans_symm, act_refl]

theorem act_injective (σ : Ω ≃ₐ[F] Ω) : Function.Injective (act σ) :=
  Function.LeftInverse.injective (act_symm_act σ)

/-- The action as a ring equivalence. -/
def actEquiv (σ : Ω ≃ₐ[F] Ω) : (Polynomial Ω)[X] ≃+* (Polynomial Ω)[X] :=
  mapEquiv (mapEquiv (σ : Ω ≃+* Ω))

theorem actEquiv_apply (σ : Ω ≃ₐ[F] Ω) (k : (Polynomial Ω)[X]) : actEquiv σ k = act σ k := by
  simp only [actEquiv, mapEquiv_apply, act]
  rfl

theorem act_map (σ : Ω ≃ₐ[F] Ω) (f : (Polynomial F)[X]) :
    act σ (f.map (mapRingHom (algebraMap F Ω))) = f.map (mapRingHom (algebraMap F Ω)) := by
  simp only [act, Polynomial.map_map, mapRingHom_comp]
  congr 2
  exact AlgHom.comp_algebraMap (σ : Ω →ₐ[F] Ω)

theorem irreducible_act (σ : Ω ≃ₐ[F] Ω) {k : (Polynomial Ω)[X]} (hk : Irreducible k) :
    Irreducible (act σ k) := by
  rw [← actEquiv_apply]; exact (MulEquiv.irreducible_iff (actEquiv σ).toMulEquiv).mpr hk

/-- The `Gal(Ω/F)`-action on the monic irreducible factors of `f` is transitive. -/
theorem act_transitive [IsGalois F Ω] (f : (Polynomial F)[X]) (hirr : Irreducible f)
    (Γ : Finset (Polynomial Ω)[X])
    (hΓ : ∀ g ∈ Γ, g.Monic ∧ Irreducible g ∧ g ∣ f.map (mapRingHom (algebraMap F Ω)))
    (hprod : ∏ g ∈ Γ, g = f.map (mapRingHom (algebraMap F Ω)))
    (hcomp : ∀ g : (Polynomial Ω)[X], g.Monic → Irreducible g →
      g ∣ f.map (mapRingHom (algebraMap F Ω)) → g ∈ Γ) :
    ∀ g ∈ Γ, ∀ h ∈ Γ, ∃ σ : Ω ≃ₐ[F] Ω, act σ g = h := by
  classical
  set f' := f.map (mapRingHom (algebraMap F Ω))
  have hstab : ∀ σ : Ω ≃ₐ[F] Ω, ∀ k ∈ Γ, act σ k ∈ Γ := by
    intro σ k hk
    obtain ⟨h1, h2, h3⟩ := hΓ k hk
    refine hcomp _ (h1.map _) (irreducible_act σ h2) ?_
    rw [← show act σ f' = f' from act_map σ f]
    exact Polynomial.map_dvd _ h3
  intro g hg h hh
  set O := Γ.filter (fun k => ∃ σ : Ω ≃ₐ[F] Ω, act σ g = k)
  set P := ∏ k ∈ O, k
  set Q := ∏ k ∈ Γ.filter (fun k => ¬ ∃ σ : Ω ≃ₐ[F] Ω, act σ g = k), k
  have hPQ : P * Q = f' := by rw [Finset.prod_filter_mul_prod_filter_not, hprod]
  have hf'0 : f' ≠ 0 := by rw [← hprod]; exact Finset.prod_ne_zero_iff.mpr fun k hk =>
    (hΓ k hk).2.1.ne_zero
  have hP0 : P ≠ 0 := left_ne_zero_of_mul (hPQ ▸ hf'0)
  have hPinv : ∀ σ : Ω ≃ₐ[F] Ω, act σ P = P := by
    intro σ
    rw [← actEquiv_apply, map_prod]
    refine Finset.prod_nbij' (act σ) (act σ.symm) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [O, Finset.mem_coe, Finset.mem_filter] at hk ⊢
      obtain ⟨hk, τ, rfl⟩ := hk
      exact ⟨hstab σ _ hk, τ.trans σ, (act_act σ τ g).symm⟩
    · intro k hk
      simp only [O, Finset.mem_coe, Finset.mem_filter] at hk ⊢
      obtain ⟨hk, τ, rfl⟩ := hk
      exact ⟨hstab σ.symm _ hk, τ.trans σ.symm, (act_act σ.symm τ g).symm⟩
    · intro k _; exact act_symm_act σ k
    · intro k _
      have := act_symm_act σ.symm k
      rwa [AlgEquiv.symm_symm] at this
    · intro k _; exact actEquiv_apply σ k
  have hQinv : ∀ σ : Ω ≃ₐ[F] Ω, act σ Q = Q := by
    intro σ
    have h1 : act σ P * act σ Q = P * Q := by
      rw [← actEquiv_apply, ← actEquiv_apply, ← map_mul, actEquiv_apply, hPQ, act_map]
    rw [hPinv σ] at h1
    exact mul_left_cancel₀ hP0 h1
  have hlift : ∀ R : (Polynomial Ω)[X], (∀ σ : Ω ≃ₐ[F] Ω, act σ R = R) →
      ∃ R0 : (Polynomial F)[X], R0.map (mapRingHom (algebraMap F Ω)) = R := by
    intro R hR
    refine exists_map_eq_of_coeff_mem _ R fun n m => mem_range_of_forall_fixed _ fun σ => ?_
    have := congrArg (fun R => (R.coeff n).coeff m) (hR σ)
    simpa [act, coeff_map] using this
  obtain ⟨P0, hP0'⟩ := hlift P hPinv
  obtain ⟨Q0, hQ0'⟩ := hlift Q hQinv
  have hinj : Function.Injective (Polynomial.map (mapRingHom (algebraMap F Ω))) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ (algebraMap F Ω).injective)
  have hf : f = P0 * Q0 := hinj (by rw [Polynomial.map_mul, hP0', hQ0', hPQ])
  have hgO : g ∈ O := Finset.mem_filter.mpr ⟨hg, AlgEquiv.refl, act_refl g⟩
  rcases hirr.isUnit_or_isUnit hf with hu | hu
  · exfalso
    have hPu : IsUnit P := by
      rw [← hP0']; exact hu.map (mapRingHom (mapRingHom (algebraMap F Ω)))
    exact (hΓ g hg).2.1.not_isUnit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ hgO) hPu)
  · have hQu : IsUnit Q := by
      rw [← hQ0']; exact hu.map (mapRingHom (mapRingHom (algebraMap F Ω)))
    have hpr : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hΓ h hh).2.1
    have hdvd : h ∣ P * Q := hPQ ▸ (hΓ h hh).2.2
    rcases hpr.dvd_or_dvd hdvd with hP | hQ
    · obtain ⟨k, hkO, hk⟩ := (hpr.dvd_finset_prod_iff _).mp hP
      obtain ⟨hkΓ, σ, rfl⟩ := Finset.mem_filter.mp hkO
      refine ⟨σ, (eq_of_monic_of_associated (hΓ h hh).1 (hΓ _ hkΓ).1 ?_).symm⟩
      exact (hΓ h hh).2.1.associated_of_dvd (hΓ _ hkΓ).2.1 hk
    · exact absurd (isUnit_of_dvd_unit hQ hQu) hpr.not_unit

end Action

end KLOS.HilbertRatFunc

end
