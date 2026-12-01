module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Minpoly.Field

set_option maxSynthPendingDepth 3

/-!
# The residue field of a nontrivial valuation ring of a function field of transcendence degree one
is algebraic over `k`
-/

@[expose] public noncomputable section

namespace KLOS

open Polynomial

variable {k E κ : Type*} [Field k] [Field E] [Field κ] [Algebra k E] [Algebra k κ]

theorem inv_mem_of_ne_zero_residue {R : Subalgebra k E}
    (hval : ∀ z : E, z ≠ 0 → z ∈ R ∨ z⁻¹ ∈ R) (ρ : R →ₐ[k] κ)
    (hnu : ∀ x : R, (∀ u : R, x * u ≠ 1) → ρ x = 0) {P : R} (hP : ρ P ≠ 0) :
    ((P : E))⁻¹ ∈ R := by
  by_contra hn
  apply hP
  apply hnu
  intro u hu
  apply hn
  have : (u : E) = (P : E)⁻¹ := by
    have h1 : (P : E) * u = 1 := by exact_mod_cast hu
    exact (eq_inv_of_mul_eq_one_right h1)
  rw [← this]; exact u.2

theorem residue_mem_base_of_trdeg_one (htr : Algebra.trdeg k E = 1) (R : Subalgebra k E)
    (hval : ∀ z : E, z ≠ 0 → z ∈ R ∨ z⁻¹ ∈ R) (ρ : R →ₐ[k] κ)
    (hnu : ∀ x : R, (∀ u : R, x * u ≠ 1) → ρ x = 0) (hnt : ∃ z : E, z ∉ R)
    (hκ : ∀ a : R, IsAlgebraic k (ρ a) → ∃ c : k, ρ a = algebraMap k κ c) (a : R) :
    ∃ c : k, ρ a = algebraMap k κ c := by
  by_cases hal : IsAlgebraic k (ρ a)
  · exact hκ a hal
  exfalso
  have ht : Transcendental k (ρ a) := hal
  have haE : Transcendental k (a : E) := by
    intro halg
    apply hal
    have h1 : IsAlgebraic k a := (isAlgebraic_algHom_iff R.val Subtype.val_injective).mp halg
    obtain ⟨p, hp0, hp⟩ := h1
    exact ⟨p, hp0, by rw [Polynomial.aeval_algHom_apply, hp, map_zero]⟩
  have hx : AlgebraicIndependent k (fun _ : PUnit => (a : E)) :=
    algebraicIndependent_unique_type_iff.mpr haE
  have hTB : IsTranscendenceBasis k (fun _ : PUnit => (a : E)) :=
    hx.isTranscendenceBasis_of_trdeg_le (by rw [htr]; exact Cardinal.one_lt_aleph0)
      (by rw [htr]; simp)
  have hAlg := hTB.isAlgebraic_field
  rw [Set.range_const] at hAlg
  -- polynomial expressions in `a` with nonzero value are units of `R`
  have hnz : ∀ r : k[X], Polynomial.aeval (a : E) r ≠ 0 →
      ((Polynomial.aeval a r : R) : E) = Polynomial.aeval (a : E) r ∧
        ((Polynomial.aeval a r : R) : E)⁻¹ ∈ R := by
    intro r hr
    have hcoe : ((Polynomial.aeval a r : R) : E) = Polynomial.aeval (a : E) r :=
      Polynomial.aeval_subalgebra_coe r R a
    refine ⟨hcoe, inv_mem_of_ne_zero_residue hval ρ hnu ?_⟩
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    rw [← Polynomial.aeval_algHom_apply]
    intro h0
    exact ht ⟨r, hr0, h0⟩
  have hL : ∀ ℓ ∈ IntermediateField.adjoin k {(a : E)}, ℓ ≠ 0 → ℓ ∈ R ∧ ℓ⁻¹ ∈ R := by
    intro ℓ hℓ hℓ0
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k (α := (a : E)) ℓ).mp hℓ
    have hp : Polynomial.aeval (a : E) p ≠ 0 := by
      intro h0; rw [hpq, h0, zero_div] at hℓ0; exact hℓ0 rfl
    have hq : Polynomial.aeval (a : E) q ≠ 0 := by
      intro h0; rw [hpq, h0, div_zero] at hℓ0; exact hℓ0 rfl
    obtain ⟨hp1, hp2⟩ := hnz p hp
    obtain ⟨hq1, hq2⟩ := hnz q hq
    rw [hp1] at hp2
    rw [hq1] at hq2
    have hpR : Polynomial.aeval (a : E) p ∈ R := hp1 ▸ (Polynomial.aeval a p : R).2
    have hqR : Polynomial.aeval (a : E) q ∈ R := hq1 ▸ (Polynomial.aeval a q : R).2
    refine ⟨?_, ?_⟩
    · rw [hpq, div_eq_mul_inv]; exact mul_mem hpR hq2
    · rw [hpq, inv_div, div_eq_mul_inv]; exact mul_mem hqR hp2
  obtain ⟨z, hz⟩ := hnt
  have hz0 : z ≠ 0 := by rintro rfl; exact hz (zero_mem R)
  have hmR : z⁻¹ ∈ R := (hval z hz0).resolve_left hz
  have hm0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
  obtain ⟨mR, hmRdef⟩ : ∃ mR : R, (mR : E) = z⁻¹ := ⟨⟨z⁻¹, hmR⟩, rfl⟩
  have hρm : ρ mR = 0 := by
    apply hnu
    intro u hu
    apply hz
    have h1 : z⁻¹ * (u : E) = 1 := by rw [← hmRdef]; simpa using congrArg Subtype.val hu
    have : (u : E) = z := by
      have := eq_inv_of_mul_eq_one_right h1
      simpa using this
    rw [← this]; exact u.2
  set L := IntermediateField.adjoin k {(a : E)} with hLdef
  have hint : IsIntegral L z⁻¹ := (hAlg.isAlgebraic z⁻¹).isIntegral
  set μ := minpoly L z⁻¹ with hμ
  have hc0 : μ.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hm0
  have hγ : ∀ i, ((μ.coeff i : L) : E) ∈ R := by
    intro i
    by_cases h : μ.coeff i = 0
    · rw [h]; simp
    · exact (hL _ (μ.coeff i).2 (by simpa using h)).1
  let γ : ℕ → R := fun i => ⟨((μ.coeff i : L) : E), hγ i⟩
  have hsum : ∑ i ∈ Finset.range (μ.natDegree + 1), γ i * mR ^ i = 0 := by
    apply Subtype.ext
    have := minpoly.aeval L z⁻¹
    rw [Polynomial.aeval_eq_sum_range] at this
    simpa [γ, Algebra.smul_def, hmRdef] using this
  have h0 : ρ (γ 0) = 0 := by
    have := congrArg ρ hsum
    rw [map_sum, Finset.sum_range_succ'] at this
    simpa [hρm, map_mul, map_pow] using this
  have hc0E : ((μ.coeff 0 : L) : E) ≠ 0 := by simpa using hc0
  obtain ⟨_, hinv⟩ := hL _ (μ.coeff 0).2 hc0E
  have : ρ (γ 0 * ⟨_, hinv⟩) = 1 := by
    have : γ 0 * (⟨_, hinv⟩ : R) = 1 := by
      apply Subtype.ext
      simp [γ, hc0E]
    rw [this, map_one]
  rw [map_mul, h0, zero_mul] at this
  exact zero_ne_one this

end KLOS

end
