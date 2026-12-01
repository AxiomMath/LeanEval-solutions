module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.FinalAux1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.FinalAux2

set_option maxSynthPendingDepth 3

/-!
# Irreducibility of a specialization from transitivity of the Galois action on the factors
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

/-- If `g0 = ∏ Γ'` over `R`, the factors are permuted transitively by `Aut(R/A)`, the
specialization `ψ0 : R → K̄` makes all factors irreducible and any automorphism of `R` is
`Gal(K̄/K)`-conjugate after `ψ0`, and the specialization of `g0` is squarefree, then the
specialization of `g0` at `c` is irreducible over `K[t]`. -/
theorem irreducible_of_transitive (K : Type*) [Field K] [CharZero K]
    (g0 : (Polynomial (Polynomial K))[X]) (hm : g0.Monic) (c : K)
    {R : Type*} [CommRing R] [IsDomain R] [Algebra (Polynomial K) R]
    (Γ' : Finset ((Polynomial R)[X])) (hne : Γ'.Nonempty)
    (hprod : g0.map (Polynomial.mapRingHom (algebraMap (Polynomial K) R)) = ∏ g ∈ Γ', g)
    (ψ0 : R →+* AlgebraicClosure K)
    (hψ0 : ψ0.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c)
    (hirr : ∀ g ∈ Γ', Irreducible (g.map (Polynomial.mapRingHom ψ0)))
    (htrans : ∀ g ∈ Γ', ∀ g' ∈ Γ', ∃ σ : R ≃ₐ[Polynomial K] R,
      g.map (Polynomial.mapRingHom (σ : R →+* R)) = g')
    (hconj : ∀ σ : R ≃ₐ[Polynomial K] R, ∃ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ψ0.comp (σ : R →+* R) = (τ : AlgebraicClosure K →+* AlgebraicClosure K).comp ψ0)
    (hsq : Squarefree (g0.map (Polynomial.mapRingHom (specHom K (AlgebraicClosure K) c)))) :
    Irreducible (g0.map (Polynomial.mapRingHom (Polynomial.evalRingHom c))) := by
  classical
  set Kb := AlgebraicClosure K
  let P : (Polynomial R)[X] → (Polynomial Kb)[X] := fun g => g.map (mapRingHom ψ0)
  let φ : (Polynomial K)[X] →+* (Polynomial Kb)[X] := mapRingHom (mapRingHom (algebraMap K Kb))
  have hφ : ∀ (τ : Kb ≃ₐ[K] Kb) (w : (Polynomial K)[X]),
      (φ w).map (mapRingHom (τ : Kb →+* Kb)) = φ w := by
    intro τ w
    have : (τ : Kb →+* Kb).comp (algebraMap K Kb) = algebraMap K Kb := by
      ext x; simp
    simp only [φ, coe_mapRingHom, Polynomial.map_map]
    rw [mapRingHom_comp, this]
  have hP : ∀ g ∈ Γ', ∀ g' ∈ Γ', ∃ τ : Kb ≃ₐ[K] Kb, (P g).map (mapRingHom (τ : Kb →+* Kb)) = P g' := by
    intro g hg g' hg'
    obtain ⟨σ, hσ⟩ := htrans g hg g' hg'
    obtain ⟨τ, hτ⟩ := hconj σ
    refine ⟨τ, ?_⟩
    simp only [P, ← hσ, Polynomial.map_map]
    rw [mapRingHom_comp, mapRingHom_comp, hτ]
  have horb : ∀ w, (∃ g ∈ Γ', P g ∣ φ w) → ∀ g' ∈ Γ', P g' ∣ φ w := by
    rintro w ⟨g, hg, hdvd⟩ g' hg'
    obtain ⟨τ, hτ⟩ := hP g hg g' hg'
    have := map_dvd (mapRingHom (mapRingHom (τ : Kb →+* Kb))) hdvd
    simpa only [coe_mapRingHom, hτ, hφ] using this
  have hspec : φ (g0.map (mapRingHom (evalRingHom c))) =
      g0.map (mapRingHom (specHom K Kb c)) := by
    simp only [φ, coe_mapRingHom, Polynomial.map_map, ← mapRingHom_comp, specHom]
  have hfbar : φ (g0.map (mapRingHom (evalRingHom c))) = ∏ g ∈ Γ', P g := by
    rw [hspec, ← hψ0, ← mapRingHom_comp, ← Polynomial.map_map, hprod, Polynomial.map_prod]
  have hsq' : Squarefree (φ (g0.map (mapRingHom (evalRingHom c)))) := hspec ▸ hsq
  have hrefl : ∀ v : (Polynomial K)[X], IsUnit (φ v) → IsUnit v := by
    intro v hv
    refine isUnit_of_isUnit_map (mapRingHom (algebraMap K Kb))
      (Polynomial.map_injective _ (algebraMap K Kb).injective) ?_ v hv
    intro r hr
    refine isUnit_of_isUnit_map (algebraMap K Kb) (algebraMap K Kb).injective ?_ r hr
    intro x hx
    exact (isUnit_iff_ne_zero.mpr fun h => by simp [h] at hx)
  obtain ⟨g₁, hg₁⟩ := hne
  refine irreducible_iff.mpr ⟨fun h => ?_, fun u v huv => ?_⟩
  · have := h.map φ
    rw [hfbar] at this
    exact (hirr g₁ hg₁).not_isUnit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ hg₁) this)
  · have e : φ u * φ v = ∏ g ∈ Γ', P g := by rw [← map_mul, ← huv, hfbar]
    have hsquv : Squarefree (φ u * φ v) := by rw [← map_mul, ← huv]; exact hsq'
    by_cases hex : ∃ g ∈ Γ', P g ∣ φ u
    · exact Or.inr (hrefl v (isUnit_of_forall_dvd Γ' P hirr _ _ e hsquv (horb u hex)))
    · have hv : ∀ g ∈ Γ', P g ∣ φ v := by
        refine horb v ⟨g₁, hg₁, ?_⟩
        have hpr : Prime (P g₁) := (hirr g₁ hg₁).prime
        rcases hpr.dvd_or_dvd (e ▸ Finset.dvd_prod_of_mem P hg₁) with h | h
        · exact absurd ⟨g₁, hg₁, h⟩ hex
        · exact h
      rw [mul_comm] at e hsquv
      exact Or.inl (hrefl u (isUnit_of_forall_dvd Γ' P hirr _ _ e hsquv hv))

/-- Squarefree specializations: for all but finitely many `c`. -/
theorem exists_squarefree_spec (K : Type*) [Field K] [CharZero K]
    (g0 : (Polynomial (Polynomial K))[X]) (hm : g0.Monic)
    (hirr : Irreducible (g0.map (Polynomial.mapRingHom
      (algebraMap (Polynomial K) (RatFunc K))))) :
    ∃ a : Polynomial K, a ≠ 0 ∧ ∀ c : K, a.eval c ≠ 0 →
      Squarefree (g0.map (Polynomial.mapRingHom (specHom K (AlgebraicClosure K) c))) := by
  classical
  set Kb := AlgebraicClosure K
  let F := RatFunc K
  let L := FractionRing (Polynomial F)
  let φ1 : (Polynomial (Polynomial K)) →+* L :=
    (algebraMap (Polynomial F) L).comp (mapRingHom (algebraMap (Polynomial K) F))
  have hφ1 : Function.Injective φ1 :=
    (IsFractionRing.injective (Polynomial F) L).comp
      (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial K) F))
  have hmF := hm.map (mapRingHom (algebraMap (Polynomial K) F))
  have hirrL : Irreducible (g0.map φ1) := by
    rw [← Polynomial.map_map]
    exact (hmF.irreducible_iff_irreducible_map_fraction_map).mp hirr
  have hres : resultant g0 (derivative g0) ≠ 0 := by
    intro h
    have h' := resultant_derivative_map φ1 g0 (natDegree_map_eq_of_injective hφ1 _)
      (natDegree_map_eq_of_injective hφ1 _)
    rw [h, map_zero] at h'
    exact resultant_ne_zero _ _ hirrL.separable h'
  obtain ⟨j, hj⟩ : ∃ j, (resultant g0 (derivative g0)).coeff j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hres (Polynomial.ext (by simpa using hc))
  refine ⟨_, hj, fun c hc => ?_⟩
  let ψ := mapRingHom (specHom K Kb c)
  have hmψ := hm.map ψ
  apply squarefree_of_resultant_ne_zero hmψ
  have hd1 : (g0.map ψ).natDegree = g0.natDegree := hm.natDegree_map ψ
  have hd2 : ((derivative g0).map ψ).natDegree = (derivative g0).natDegree := by
    rw [← derivative_map, natDegree_derivative, natDegree_derivative, hd1]
  rw [resultant_derivative_map ψ g0 hd1 hd2]
  intro h
  have := congrArg (fun q => q.coeff j) h
  simp only [ψ, coe_mapRingHom, coeff_map, coeff_zero, specHom, RingHom.comp_apply,
    coe_evalRingHom] at this
  exact hc ((algebraMap K Kb).injective (by simpa using this))

end KLOS.HilbertRatFunc

end
