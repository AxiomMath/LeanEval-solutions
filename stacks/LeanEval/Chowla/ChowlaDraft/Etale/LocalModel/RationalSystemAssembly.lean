module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.RationalSystemLemmas
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Assembly of the `ℚ_ℓ`-cohomology system of the `𝔽_q`-model

* `exists_model`: a finite-dimensional space with an endomorphism is isomorphic to `Fin r → K`
  (universe `0`), compatibly with traces of powers and invertibility.
* `subsingleton_Hc_zero`: for `G = 0` the open `U_G` is empty.
* `exists_rationalCohomologySystem_kummer_univ`: the system for `Fq` and `E` in the universe of `k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology

universe u v

namespace ChowlaDraft
namespace LocalModel

/-- Transport a finite-dimensional endomorphism to the universe-`0` model `Fin r → K`. -/
theorem exists_model {K : Type} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (F : Module.End K V) :
    ∃ e : V ≃ₗ[K] (Fin (Module.finrank K V) → K),
      (IsUnit F → IsUnit (e.conj F)) ∧
      ∀ d : ℕ, LinearMap.trace K _ (e.conj F ^ d) = LinearMap.trace K V (F ^ d) := by
  refine ⟨(Module.finBasis K V).equivFun, fun h => h.map (LinearEquiv.conjRingEquiv _), fun d => ?_⟩
  have : (Module.finBasis K V).equivFun.conj F ^ d =
      (Module.finBasis K V).equivFun.conj (F ^ d) :=
    (map_pow (LinearEquiv.conjRingEquiv (Module.finBasis K V).equivFun) F d).symm
  rw [this, LinearMap.trace_conj']

attribute [local instance] HasDerivedCategory.standard in
/-- For `G = 0` the open `U_G` is empty, so all its compactly supported cohomology vanishes. -/
theorem subsingleton_Hc_zero {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime]
    (hk : ringChar k ≠ 2) {n : ℕ} (i : ℤ) :
    Subsingleton (Kummer.Hc k ℓ (0 : MvPolynomial (Fin n) k) hk i) := by
  haveI : Subsingleton (PrincipalOpenRing k n (0 : MvPolynomial (Fin n) k)) := by
    have : IsUnit (algebraMap (MvPolynomial (Fin n) k) (PrincipalOpenRing k n 0) 0) :=
      Kummer.isUnit_G 0
    rw [map_zero] at this
    exact subsingleton_of_zero_eq_one (isUnit_zero_iff.1 this)
  haveI : IsEmpty (Kummer.U k (0 : MvPolynomial (Fin n) k)) := by
    show IsEmpty (PrimeSpectrum (PrincipalOpenRing k n (0 : MvPolynomial (Fin n) k)))
    infer_instance
  have := isZero_compactlySupportedCohomologyGroup_of_isEmpty.{u} k
    (Kummer.toSpec (0 : MvPolynomial (Fin n) k)) (Kummer.compactification k 0) (ZMod ℓ)
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (Kummer.kummerSheaf k ℓ 0 hk)) i
  exact ModuleCat.isZero_iff_subsingleton.1 this

/-- **The `ℚ_ℓ`-cohomology system of the `𝔽_q`-model**, `Fq` and `E` in the universe of `k`
(`exists_rationalCohomologySystem_kummer` is its transport to arbitrary universes). -/
theorem exists_rationalCohomologySystem_kummer_univ {k : Type u} [Field k] [IsAlgClosed k]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓK : IsUnit (ℓ : k)) (hk : ringChar k ≠ 2)
    (Fq : Type u) [Field Fq] [Finite Fq] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]
    {n : ℕ} (G₀ : MvPolynomial (Fin n) Fq)
    (hconc : ∀ i : ℤ, i ≠ n →
      Subsingleton (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) G₀) hk i)) :
    ∃ (ι : ℚ_[ℓ] →+* ℂ) (H : ℤ → Type) (_ : ∀ i, AddCommGroup (H i))
      (_ : ∀ i, Module ℚ_[ℓ] (H i)) (_ : ∀ i, FiniteDimensional ℚ_[ℓ] (H i))
      (F : ∀ i, Module.End ℚ_[ℓ] (H i)),
      (∀ i : ℤ, i ≠ n → Subsingleton (H i)) ∧
      Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) G₀) hk n) ≤
        Module.finrank ℚ_[ℓ] (H n) ∧ (∀ i, IsUnit (F i)) ∧
      ∀ (E : Type u) [Field E] [Fintype E] [DecidableEq E] [Algebra Fq E],
        ∀ d ≥ 1, Module.finrank Fq E = d →
          ι (∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) *
              LinearMap.trace ℚ_[ℓ] (H i) (F i ^ d)) =
            ∑ v : Fin n → E,
              ((quadraticChar E (MvPolynomial.eval v
                (MvPolynomial.map (algebraMap Fq E) G₀)) : ℤ) : ℂ) := by
  classical
  obtain ⟨ι⟩ := nonempty_padic_ringHom_complex ℓ
  by_cases h0 : G₀ = 0
  · subst h0
    have hsub : ∀ i, Subsingleton (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k)
        (0 : MvPolynomial (Fin n) Fq)) hk i) := fun i => by
      rw [map_zero]; exact subsingleton_Hc_zero ℓ hk i
    refine ⟨ι, fun _ => PUnit, inferInstance, inferInstance, inferInstance, fun _ => 1,
      fun i _ => inferInstance, ?_, fun i => isUnit_one, ?_⟩
    · rw [Module.finrank_zero_of_subsingleton (R := ZMod ℓ) (M := Kummer.Hc k ℓ _ hk n)]
      exact Nat.zero_le _
    · intro E _ _ _ _ d _ _
      simp [Module.finrank_zero_of_subsingleton]
  · haveI := PrincipalOpenRing.connectedSpace h0
    letI : Fintype Fq := Fintype.ofFinite Fq
    have hchar : ringChar Fq = ringChar k := Algebra.ringChar_eq Fq k
    have hF : ringChar Fq ≠ 2 := hchar ▸ hk
    haveI : IsAlgClosure Fq k := ⟨inferInstance, inferInstance⟩
    have hℓ : ℓ ≠ ringChar Fq := by
      intro h
      have hz : (ℓ : k) = 0 := by
        rw [h, hchar]; exact ringChar.Nat.cast_ringChar
      exact hℓK.ne_zero hz
    haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
    obtain ⟨q, -, hcard⟩ := FiniteField.card Fq (ringChar Fq)
    haveI hfd := RationalSystem.finiteDimensional_cohomology G₀ hF ℓ hℓ k
    choose e he using fun i => exists_model
      (RationalSystem.frobenius G₀ hF ℓ k (ringChar Fq) q hcard i).hom
    refine ⟨ι, fun i => Fin (Module.finrank ℚ_[ℓ] (RationalSystem.cohomology G₀ hF ℓ k i)) → ℚ_[ℓ],
      inferInstance, inferInstance, inferInstance,
      fun i => (e i).conj (RationalSystem.frobenius G₀ hF ℓ k (ringChar Fq) q hcard i).hom,
      ?_, ?_, ?_, ?_⟩
    · intro i hi
      haveI := RationalSystem.subsingleton_cohomology G₀ hF ℓ hℓ k hk hconc i hi
      exact (e i).symm.injective.subsingleton
    · refine (RationalSystem.finrank_Hc_le_finrank_cohomology G₀ hF ℓ hℓ k hk hconc).trans ?_
      simp
    · exact fun i => (he i).1 (RationalSystem.isUnit_frobenius G₀ hF ℓ hℓ k _ q hcard i)
    · intro E _ _ _ _ d hd hdE
      have h := RationalSystem.trace_frobenius_pow G₀ hF ℓ hℓ k _ q hcard E d hd hdE
      simp only [(he _).2]
      rw [h]
      simp

end LocalModel
end ChowlaDraft
