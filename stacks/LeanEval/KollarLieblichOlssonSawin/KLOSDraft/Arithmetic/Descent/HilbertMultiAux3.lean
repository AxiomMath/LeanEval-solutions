module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertMultiAux1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertMultiAux2
public import Mathlib.FieldTheory.RatFunc.IntermediateField

set_option maxSynthPendingDepth 3

/-!
# Key lemma: specialization of a polynomial with a root in a finite extension
-/

@[expose] public noncomputable section

open Polynomial IntermediateField KLOS.HilbertRatFunc

namespace KLOS.Descent

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra (RatFunc K) E]
  [Algebra (Polynomial K) E] [IsScalarTower (Polynomial K) (RatFunc K) E]
  [FiniteDimensional (RatFunc K) E]

theorem exists_good_s (ζ θ : E) (hint : IsIntegral (Polynomial K) ζ)
    (hζ : Algebra.adjoin (RatFunc K) {ζ} = ⊤)
    (f : (Polynomial K)[X]) (hf0 : f ≠ 0) (hθ : aeval θ f = 0)
    (hd : f.natDegree ≤ Module.finrank (RatFunc K) (RatFunc K)⟮θ⟯) :
    ∃ s : Polynomial K, s ≠ 0 ∧ ∀ c : K, s.eval c ≠ 0 →
      Irreducible ((minpoly (Polynomial K) ζ).map (evalRingHom c)) →
      Irreducible (f.map (evalRingHom c)) := by
  classical
  have hA : Function.Injective (algebraMap (Polynomial K) E) := by
    rw [IsScalarTower.algebraMap_eq (Polynomial K) (RatFunc K) E]
    exact (algebraMap (RatFunc K) E).injective.comp (IsFractionRing.injective _ _)
  set M : IntermediateField (RatFunc K) E := (RatFunc K)⟮θ⟯ with hM
  have hθalg : IsAlgebraic (RatFunc K) θ := Algebra.IsAlgebraic.isAlgebraic θ
  have hζM : IsIntegral M ζ := Algebra.IsIntegral.isIntegral ζ
  set h := minpoly M ζ with hh
  set r := h.natDegree with hr
  let x : ℕ → E := fun j => ((h.coeff j : M) : E)
  have hx : ∀ j, x j ∈ Algebra.adjoin (RatFunc K) {θ} := by
    intro j
    have : x j ∈ (RatFunc K)⟮θ⟯.toSubalgebra := (h.coeff j).2
    rwa [adjoin_simple_toSubalgebra_of_isAlgebraic hθalg] at this
  choose t ht0 B hB using fun j => exists_mul_eq_aeval (A := Polynomial K) (F := RatFunc K)
    θ (x j) (hx j)
  obtain ⟨s1, hs1, hT⟩ := exists_mul_mem_adjoin_finset (A := Polynomial K) hζ
    (insert θ ((Finset.range (r + 1)).image x))
  have hθS : θ ∈ ringS hA ζ hs1 :=
    mem_ringS_of_mul_mem hA hs1 (hT θ (Finset.mem_insert_self _ _))
  have hxS : ∀ j ≤ r, x j ∈ ringS hA ζ hs1 := fun j hj =>
    mem_ringS_of_mul_mem hA hs1 (hT _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩)))
  have hs : s1 * f.leadingCoeff * ∏ j ∈ Finset.range (r + 1), t j ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs1 (leadingCoeff_ne_zero.2 hf0))
      (Finset.prod_ne_zero_iff.2 fun j _ => ht0 j)
  refine ⟨_, hs, fun c hc hirr => ?_⟩
  simp only [eval_mul, eval_prod] at hc
  have hc1 : s1.eval c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcl : f.leadingCoeff.eval c ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hct : ∀ j ≤ r, (t j).eval c ≠ 0 := fun j hj =>
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hc)) j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  obtain ⟨ψ, hψ⟩ := exists_spec_hom K hA hint hs1 c hc1 hirr
  let θS : (ringS hA ζ hs1) := ⟨θ, hθS⟩
  let ζS : (ringS hA ζ hs1) := ⟨ζ, zeta_mem_ringS hA hs1⟩
  have hψ' : ψ.comp (algebraMap (Polynomial K) (ringS hA ζ hs1)) =
      (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c) :=
    RingHom.ext hψ
  have hSinj : Function.Injective (algebraMap (ringS hA ζ hs1) E) := Subtype.val_injective
  -- transport of a root
  have hroot : ∀ (g : (Polynomial K)[X]) (ρ : (ringS hA ζ hs1)), aeval (ρ : E) g = 0 →
      aeval (ψ ρ) (g.map (evalRingHom c)) = 0 := by
    intro g ρ hg
    have h1 : aeval ρ g = 0 := by
      apply Subtype.ext
      have := Polynomial.aeval_algHom_apply (ringS hA ζ hs1).val ρ g
      simpa [hg] using this.symm
    have h2 := congrArg ψ h1
    rw [aeval_def, hom_eval₂, hψ', map_zero] at h2
    rw [aeval_def, eval₂_map]
    exact h2
  have hη : aeval (ψ θS) (f.map (evalRingHom c)) = 0 := hroot f θS hθ
  have hz : aeval (ψ ζS) ((minpoly (Polynomial K) ζ).map (evalRingHom c)) = 0 :=
    hroot _ ζS (minpoly.aeval _ ζ)
  set η := ψ θS with hηdef
  set z := ψ ζS with hzdef
  have hpm : ((minpoly (Polynomial K) ζ).map (evalRingHom c)).Monic :=
    (minpoly.monic hint).map _
  have hzmin : minpoly K z = (minpoly (Polynomial K) ζ).map (evalRingHom c) :=
    (minpoly.eq_of_irreducible_of_monic hirr hz hpm).symm
  have hzint : IsIntegral K z := ⟨_, hpm, by rw [← aeval_def]; exact hz⟩
  have hD : Module.finrank K K⟮z⟯ = (minpoly (Polynomial K) ζ).natDegree := by
    rw [adjoin.finrank hzint, hzmin, (minpoly.monic hint).natDegree_map]
  have hfc0 : f.map (evalRingHom c) ≠ 0 := by
    intro h0
    apply hcl
    have := congrArg (fun p => p.coeff f.natDegree) h0
    rw [coeff_map, coeff_zero] at this
    exact this
  have hηint : IsIntegral K η := (IsAlgebraic.isIntegral ⟨_, hfc0, hη⟩)
  -- the polynomial q
  have hE : (h.map (algebraMap M E)).Monic := (minpoly.monic hζM).map _
  have hlift : h.map (algebraMap M E) ∈ Polynomial.lifts (algebraMap (ringS hA ζ hs1) E) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    by_cases hj : j ≤ r
    · exact ⟨⟨_, hxS j hj⟩, by rw [coeff_map]; rfl⟩
    · refine ⟨0, ?_⟩
      rw [coeff_map, coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨hS, hShE⟩ := (mem_lifts _).1 hlift
  have hSmon : hS.Monic := Polynomial.monic_of_injective hSinj (hShE ▸ hE)
  have hSdeg : hS.natDegree = r := by
    rw [← natDegree_map_eq_of_injective hSinj, hShE, natDegree_map]
  have hqmon : (hS.map (ψ : (ringS hA ζ hs1) →+* AlgebraicClosure K)).Monic := hSmon.map _
  have hqdeg : (hS.map (ψ : (ringS hA ζ hs1) →+* AlgebraicClosure K)).natDegree = r := by
    rw [hSmon.natDegree_map, hSdeg]
  have hq0 : aeval z (hS.map (ψ : (ringS hA ζ hs1) →+* AlgebraicClosure K)) = 0 := by
    have h1 : hS.eval ζS = 0 := by
      apply hSinj
      have := Polynomial.eval₂_at_apply (algebraMap (ringS hA ζ hs1) E) ζS (p := hS)
      rw [map_zero, ← this, ← eval_map, hShE, eval_map, ← aeval_def]
      exact minpoly.aeval M ζ
    have e1 : aeval z (hS.map (ψ : (ringS hA ζ hs1) →+* AlgebraicClosure K)) =
        eval z (hS.map (ψ : (ringS hA ζ hs1) →+* AlgebraicClosure K)) :=
      congrFun (coe_aeval_eq_eval z) _
    rw [e1, eval_map, hzdef, Polynomial.eval₂_at_apply, h1, map_zero]
  have hψaeval : ∀ g : (Polynomial K)[X], ψ (aeval θS g) = aeval η (g.map (evalRingHom c)) := by
    intro g
    rw [aeval_def, hom_eval₂, hψ', aeval_def, eval₂_map]
  have hcoef : ∀ j, (hS.map (ψ : (ringS hA ζ hs1) →+* AlgebraicClosure K)).coeff j ∈ K⟮η⟯ := by
    intro j
    by_cases hj : j ≤ r
    · rw [coeff_map]
      have hy : algebraMap (ringS hA ζ hs1) E (hS.coeff j) = x j := by
        have := congrArg (fun p => p.coeff j) hShE
        simpa [coeff_map] using this
      have hrel : algebraMap (Polynomial K) (ringS hA ζ hs1) (t j) * hS.coeff j =
          aeval θS (B j) := by
        apply hSinj
        have h2 : algebraMap (ringS hA ζ hs1) E (aeval θS (B j)) = aeval θ (B j) := by
          have := Polynomial.aeval_algHom_apply (ringS hA ζ hs1).val θS (B j)
          exact this.symm
        rw [h2, map_mul, hy, ← IsScalarTower.algebraMap_apply]
        exact hB j
      have hu := hct j hj
      have h3 := congrArg ψ hrel
      rw [map_mul, hψ, hψaeval] at h3
      have h4 : ψ (hS.coeff j) = algebraMap K (AlgebraicClosure K) (((t j).eval c)⁻¹) *
          aeval η ((B j).map (evalRingHom c)) := by
        rw [← h3, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
      rw [h4]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.algebra_adjoin_le_adjoin K {η} (aeval_mem_adjoin_singleton K η))
    · rw [coeff_map, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _
  have hle := finrank_adjoin_le_mul η z hηint _ hqmon hq0 hcoef
  rw [hqdeg, hD] at hle
  have hminF : minpoly (RatFunc K) ζ = (minpoly (Polynomial K) ζ).map
      (algebraMap (Polynomial K) (RatFunc K)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hint
  have hζalg : IsIntegral (RatFunc K) ζ := Algebra.IsIntegral.isIntegral ζ
  have hζtop : (RatFunc K)⟮ζ⟯ = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hζalg.isAlgebraic, hζ,
      IntermediateField.top_toSubalgebra]
  have hFE : Module.finrank (RatFunc K) E ≤ (minpoly (Polynomial K) ζ).natDegree := by
    have := adjoin.finrank hζalg
    rw [hζtop, finrank_top', hminF, (minpoly.monic hint).natDegree_map] at this
    exact this.le
  have hrM : r ≤ Module.finrank M E := minpoly.natDegree_le (A := M) (B := E) ζ
  have hrpos : 0 < r := minpoly.natDegree_pos hζM
  have hmul := Module.finrank_mul_finrank (RatFunc K) M E
  have h5 : f.natDegree * r ≤ r * Module.finrank K K⟮η⟯ := by
    calc f.natDegree * r ≤ Module.finrank (RatFunc K) M * Module.finrank M E :=
          Nat.mul_le_mul hd hrM
      _ = Module.finrank (RatFunc K) E := hmul
      _ ≤ _ := hFE
      _ ≤ _ := hle
  have h6 : f.natDegree ≤ Module.finrank K K⟮η⟯ := by
    rw [mul_comm r] at h5
    exact Nat.le_of_mul_le_mul_right h5 hrpos
  rw [adjoin.finrank hηint] at h6
  have hdvd : minpoly K η ∣ f.map (evalRingHom c) := minpoly.dvd K η hη
  have hfdeg : (f.map (evalRingHom c)).natDegree = f.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ hcl
  obtain ⟨g, hg⟩ := hdvd
  have hg0 : g ≠ 0 := by rintro rfl; exact hfc0 (by simpa using hg)
  have hgdeg : g.natDegree = 0 := by
    have := natDegree_mul (minpoly.ne_zero hηint) hg0
    rw [← hg, hfdeg] at this
    omega
  rw [eq_C_of_natDegree_eq_zero hgdeg] at hg
  rw [hg]
  refine (irreducible_mul_isUnit ?_).2 (minpoly.irreducible hηint)
  rw [isUnit_C]
  exact isUnit_iff_ne_zero.2 (fun h0 => hg0 (by rw [eq_C_of_natDegree_eq_zero hgdeg, h0, map_zero]))

end KLOS.Descent

end
