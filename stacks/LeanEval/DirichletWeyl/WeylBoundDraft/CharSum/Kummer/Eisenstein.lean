module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.AdjoinRoot

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Irreducibility of `X^n - π / D` and the domain property of its adjoin-root ring

* `irreducible_C_mul_X_pow_sub_C_of_prime`: for a prime `π` of a domain `R`, `D` coprime to `π`
  and `n > 0`, the polynomial `D X^n - π ∈ R[X]` is irreducible (Eisenstein at `π`).
* `isDomain_adjoinRoot_of_irreducible_map`: for a monic `f` over a domain `A` with an injective
  map to a field `L` in which `f` becomes irreducible, `A[X]/(f)` is a domain.
-/

@[expose] public section

open Polynomial

namespace DirichletWeylBound.CharSum.Kummer

theorem isPrimitive_C_mul_X_pow_sub_C_of_prime {R : Type*} [CommRing R] [IsDomain R] {π D : R}
    (hπ : Prime π) (hD : ¬ π ∣ D) {n : ℕ} (hn : 0 < n) :
    (C D * (X : R[X]) ^ n - C π).IsPrimitive := by
  have hcoeff : ∀ m, (C D * (X : R[X]) ^ n - C π).coeff m =
      (if m = n then D else 0) - (if m = 0 then π else 0) := by
    intro m
    simp [coeff_C, coeff_X_pow]
  intro r hr
  have h1 : r ∣ D := by
    have := (C_dvd_iff_dvd_coeff r _).1 hr n
    rwa [hcoeff, ite_eq_left rfl, ite_eq_right hn.ne', sub_zero] at this
  have h2 : r ∣ π := by
    have := (C_dvd_iff_dvd_coeff r _).1 hr 0
    rw [hcoeff, ite_eq_right (Ne.symm hn.ne'), ite_eq_left rfl, zero_sub, dvd_neg] at this
    exact this
  obtain ⟨c, hc⟩ := h2
  rcases (hπ.irreducible.isUnit_or_isUnit hc) with h | h
  · exact h
  · exfalso
    apply hD
    obtain ⟨u, rfl⟩ := h
    refine dvd_trans ?_ h1
    exact ⟨↑u⁻¹, by rw [hc]; simp⟩

theorem irreducible_C_mul_X_pow_sub_C_of_prime {R : Type*} [CommRing R] [IsDomain R] {π D : R}
    (hπ : Prime π) (hD : ¬ π ∣ D) {n : ℕ} (hn : 0 < n) :
    Irreducible (C D * (X : R[X]) ^ n - C π) := by
  have hD0 : D ≠ 0 := fun h => hD (h ▸ dvd_zero π)
  have hcoeff : ∀ m, (C D * (X : R[X]) ^ n - C π).coeff m =
      (if m = n then D else 0) - (if m = 0 then π else 0) := by
    intro m
    simp [coeff_C, coeff_X_pow]
  have hnat : (C D * (X : R[X]) ^ n - C π).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans (by simp)
      · simp
    · rw [hcoeff]; simp [hn.ne', hD0]
  have hdeg : (C D * (X : R[X]) ^ n - C π).degree = n := by
    rw [degree_eq_natDegree, hnat]
    intro h; rw [h] at hnat; simp at hnat; omega
  have hP : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  have hlead : (C D * (X : R[X]) ^ n - C π).leadingCoeff = D := by
    rw [leadingCoeff, hnat, hcoeff]; simp [hn.ne']
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ ?_
  · rw [hlead, Ideal.mem_span_singleton]; exact hD
  · intro m hm
    rw [hdeg] at hm
    have hmn : m < n := by exact_mod_cast hm
    rw [hcoeff, ite_eq_right hmn.ne]
    split_ifs
    · simp
    · simp
  · rw [hdeg]; exact_mod_cast hn
  · rw [hcoeff, ite_eq_right (Ne.symm hn.ne'), ite_eq_left rfl, zero_sub, Ideal.neg_mem_iff,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two]
    intro h
    have h1 : π ∣ 1 := (mul_dvd_mul_iff_left hπ.ne_zero).1 (by rwa [mul_one])
    exact hπ.not_dvd_one h1
  · exact isPrimitive_C_mul_X_pow_sub_C_of_prime hπ hD hn

/-- For a monic `f` over a domain `A` which stays irreducible over a field `L ⊇ A`, the ring
`A[X]/(f)` is a domain (it embeds in the field `L[X]/(f)`). -/
theorem isDomain_adjoinRoot_of_irreducible_map {A L : Type*} [CommRing A] [IsDomain A] [Field L]
    (φ : A →+* L) (hφ : Function.Injective φ) {f : A[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map φ)) : IsDomain (AdjoinRoot f) := by
  have : Fact (Irreducible (f.map φ)) := ⟨hirr⟩
  have hroot : f.eval₂ ((AdjoinRoot.of (f.map φ)).comp φ) (AdjoinRoot.root (f.map φ)) = 0 := by
    rw [← eval₂_map]; exact AdjoinRoot.eval₂_root _
  let ψ : AdjoinRoot f →+* AdjoinRoot (f.map φ) :=
    AdjoinRoot.lift ((AdjoinRoot.of (f.map φ)).comp φ) (AdjoinRoot.root (f.map φ)) hroot
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using AdjoinRoot.induction_on with | _ a => ?_
    have h1 : ψ (AdjoinRoot.mk f a) = AdjoinRoot.mk (f.map φ) (a.map φ) := by
      rw [AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq, aeval_def, eval₂_map]
      rfl
    rw [h1, AdjoinRoot.mk_eq_zero] at hx
    rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hf]
    have h2 : (a %ₘ f).map φ = 0 := by
      rw [Polynomial.map_modByMonic _ hf]
      exact (modByMonic_eq_zero_iff_dvd (hf.map φ)).2 hx
    exact (Polynomial.map_injective φ hφ) (by rw [h2, Polynomial.map_zero])
  exact hψ.isDomain ψ

end DirichletWeylBound.CharSum.Kummer
