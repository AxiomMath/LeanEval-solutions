module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.RationalSystemAssembly

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Universe transport for the `ℚ_ℓ`-cohomology system

`exists_rationalCohomologySystem_kummer_univ` needs `Fq`, `E` in the universe of `k`.  For arbitrary
`Fq : Type*` we replace `Fq` by its image in `k` and `E : Type` by `ULift E`.
-/

@[expose] public noncomputable section

universe u v

namespace ChowlaDraft
namespace LocalModel

/-- The quadratic character is invariant under ring isomorphisms of finite fields. -/
theorem quadraticChar_ringEquiv' {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L]
    [Fintype L] [DecidableEq L] (e : K ≃+* L) (x : K) :
    quadraticChar K x = quadraticChar L (e x) := by
  by_cases h0 : x = 0
  · simp [h0]
  · have h0' : e x ≠ 0 := by simpa using h0
    rw [quadraticChar_apply, quadraticChar_apply, quadraticCharFun, quadraticCharFun]
    have : IsSquare (e x) ↔ IsSquare x := by
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨e.symm r, by apply e.injective; simpa using hr⟩
      · rintro ⟨r, hr⟩
        exact ⟨e r, by rw [hr, map_mul]⟩
    simp [h0, h0', this]

/-- Transport of the character sum of a polynomial along a ring isomorphism of finite fields. -/
theorem sum_quadraticChar_ringEquiv {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L]
    [Fintype L] [DecidableEq L] {n : ℕ} (e : K ≃+* L) (P : MvPolynomial (Fin n) K) :
    ∑ v : Fin n → K, ((quadraticChar K (MvPolynomial.eval v P) : ℤ) : ℂ) =
      ∑ v : Fin n → L, ((quadraticChar L (MvPolynomial.eval v (MvPolynomial.map (e : K →+* L) P)) : ℤ) : ℂ) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e.toEquiv) _ _ fun v => ?_
  rw [quadraticChar_ringEquiv' e]
  congr 3
  have h1 : e (MvPolynomial.eval v P) = MvPolynomial.eval₂ (e : K →+* L) (e ∘ v) P := by
    exact MvPolynomial.eval₂_comp_left (e : K →+* L) (RingHom.id K) v P
  rw [h1, MvPolynomial.eval_map]
  rfl

/-- **`exists_rationalCohomologySystem_kummer`** for `Fq : Type v`, `E : Type`, obtained from the
universe-matched version by replacing `Fq` by its image in `k` and `E` by `ULift E`. -/
theorem exists_rationalCohomologySystem_kummer_general {k : Type u} [Field k] [IsAlgClosed k]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓK : IsUnit (ℓ : k)) (hk : ringChar k ≠ 2)
    (Fq : Type v) [Field Fq] [Finite Fq] [Algebra Fq k] [Algebra.IsAlgebraic Fq k]
    {n : ℕ} (G₀ : MvPolynomial (Fin n) Fq)
    (hconc : ∀ i : ℤ, i ≠ n →
      Subsingleton (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) G₀) hk i)) :
    ∃ (ι : ℚ_[ℓ] →+* ℂ) (H : ℤ → Type) (_ : ∀ i, AddCommGroup (H i))
      (_ : ∀ i, Module ℚ_[ℓ] (H i)) (_ : ∀ i, FiniteDimensional ℚ_[ℓ] (H i))
      (F : ∀ i, Module.End ℚ_[ℓ] (H i)),
      (∀ i : ℤ, i ≠ n → Subsingleton (H i)) ∧
      Module.finrank (ZMod ℓ) (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq k) G₀) hk n) ≤
        Module.finrank ℚ_[ℓ] (H n) ∧ (∀ i, IsUnit (F i)) ∧
      ∀ (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra Fq E],
        ∀ d ≥ 1, Module.finrank Fq E = d →
          ι (∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) *
              LinearMap.trace ℚ_[ℓ] (H i) (F i ^ d)) =
            ∑ v : Fin n → E,
              ((quadraticChar E (MvPolynomial.eval v
                (MvPolynomial.map (algebraMap Fq E) G₀)) : ℤ) : ℂ) := by
  classical
  letI : Fintype Fq := Fintype.ofFinite Fq
  let Fq' := (⊥ : IntermediateField Fq k)
  let e : Fq ≃+* Fq' := (IntermediateField.botEquiv Fq k).symm.toRingEquiv
  have he : ∀ x, algebraMap Fq' k (e x) = algebraMap Fq k x := fun x => by
    have : e x = algebraMap Fq Fq' x := ((IntermediateField.botEquiv Fq k).symm.commutes x)
    rw [this, ← IsScalarTower.algebraMap_apply]
  haveI : Finite Fq' := Finite.of_equiv Fq e.toEquiv
  haveI : Algebra.IsAlgebraic Fq' k := Algebra.IsAlgebraic.tower_top (K := Fq) Fq'
  set G₀' : MvPolynomial (Fin n) Fq' := MvPolynomial.map (e : Fq →+* Fq') G₀ with hG₀'
  have hmap : MvPolynomial.map (algebraMap Fq' k) G₀' = MvPolynomial.map (algebraMap Fq k) G₀ := by
    rw [hG₀', MvPolynomial.map_map]
    congr 1
  have hconc' : ∀ i : ℤ, i ≠ n →
      Subsingleton (Kummer.Hc k ℓ (MvPolynomial.map (algebraMap Fq' k) G₀') hk i) := by
    rw [hmap]; exact hconc
  obtain ⟨ι, H, i1, i2, i3, F, hvan, hdim, hunit, htr⟩ :=
    exists_rationalCohomologySystem_kummer_univ hℓK hk Fq' G₀' hconc'
  refine ⟨ι, H, i1, i2, i3, F, hvan, ?_, hunit, ?_⟩
  · rw [← hmap]; exact hdim
  · intro E _ _ _ _ d hd hdE
    let E' := ULift.{u} E
    letI : Fintype Fq' := Fintype.ofEquiv Fq e.toEquiv
    letI : Fintype E' := inferInstanceAs (Fintype (ULift E))
    letI : DecidableEq E' := Classical.decEq _
    let φ : E ≃+* E' := ULift.ringEquiv.symm
    letI : Algebra Fq' E' :=
      ((φ : E →+* E').comp ((algebraMap Fq E).comp (e.symm : Fq' →+* Fq))).toAlgebra
    have halg : ∀ x : Fq, algebraMap Fq' E' (e x) = φ (algebraMap Fq E x) := fun x => by
      show φ (algebraMap Fq E (e.symm (e x))) = _
      rw [e.symm_apply_apply]
    have hdE' : Module.finrank Fq' E' = d := by
      have h1 : Fintype.card E' = Fintype.card Fq' ^ Module.finrank Fq' E' :=
        Module.card_eq_pow_finrank
      have h2 : Fintype.card E = Fintype.card Fq ^ d := by
        rw [← hdE]; exact Module.card_eq_pow_finrank
      have h3 : Fintype.card E' = Fintype.card E := Fintype.card_ulift E
      have h4 : Fintype.card Fq' = Fintype.card Fq := Fintype.card_congr e.symm.toEquiv
      rw [h3, h2, h4] at h1
      exact (Nat.pow_right_injective (Fintype.one_lt_card (α := Fq)) h1).symm
    rw [htr E' d hd hdE', sum_quadraticChar_ringEquiv φ]
    congr 1
    funext v
    have : MvPolynomial.map (φ : E →+* E') (MvPolynomial.map (algebraMap Fq E) G₀) =
        MvPolynomial.map (algebraMap Fq' E') G₀' := by
      rw [hG₀', MvPolynomial.map_map, MvPolynomial.map_map]
      have hc : (φ : E →+* E').comp (algebraMap Fq E) = (algebraMap Fq' E').comp (e : Fq →+* Fq') :=
        RingHom.ext fun x => (halg x).symm
      rw [hc]
    rw [this]

end LocalModel
end ChowlaDraft
