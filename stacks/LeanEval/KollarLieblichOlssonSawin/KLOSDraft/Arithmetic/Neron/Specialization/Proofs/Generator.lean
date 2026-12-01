module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# A generator and a conductor for a finite domain over a domain (helper for node HG)

`B` a domain, finite and faithful over a domain `A`, `K = Frac A`, `L = Frac B` finite separable over
`K`.  Then there are `θ ∈ B` with `K(θ) = L` and `d ∈ A \ {0}` with `d • B ⊆ A[θ]`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Neron.Spec.Proofs

variable {A K B L : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
  [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]

theorem exists_mul_mem_range (α : L) :
    ∃ a : A, a ≠ 0 ∧ ∃ b : B, algebraMap B L b = algebraMap A L a * α := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) α
  have hy0 : (y : B) ≠ 0 := nonZeroDivisors.ne_zero hy
  have hint : IsIntegral A (y : B) := Algebra.IsIntegral.isIntegral _
  have hne := Ideal.comap_ne_bot_of_integral_mem (R := A) (I := Ideal.span {(y : B)}) hy0
    (Ideal.subset_span rfl) hint
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (by simpa using ha)
  refine ⟨a, ha0, x * t, ?_⟩
  have hyL : algebraMap B L y ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hy0
  rw [IsScalarTower.algebraMap_apply A B L, ← ht]
  simp only [map_mul, div_eq_mul_inv]
  field_simp

include A in
theorem exists_generator [Algebra.IsSeparable K L] [FiniteDimensional K L] :
    ∃ θ : B, IntermediateField.adjoin K {algebraMap B L θ} = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨a, ha, b, hb⟩ := exists_mul_mem_range (A := A) (B := B) α
  refine ⟨b, ?_⟩
  have ha' : algebraMap A K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha
  rw [eq_top_iff, ← hα]
  rw [IntermediateField.adjoin_simple_le_iff]
  have : α = (algebraMap K L (algebraMap A K a))⁻¹ * algebraMap B L b := by
    rw [hb, IsScalarTower.algebraMap_apply A K L]
    have : algebraMap K L (algebraMap A K a) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha'
    field_simp
  rw [this]
  exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
    (IntermediateField.mem_adjoin_simple_self _ _)

theorem exists_smul_mem_adjoin [FiniteDimensional K L] (θ : B)
    (hθ : IntermediateField.adjoin K {algebraMap B L θ} = ⊤) (b : B) :
    ∃ d : A, d ≠ 0 ∧ d • b ∈ Algebra.adjoin A {θ} := by
  have hmem : algebraMap B L b ∈ IntermediateField.adjoin K {algebraMap B L θ} := by
    rw [hθ]; trivial
  have halg : IsAlgebraic K (algebraMap B L θ) := Algebra.IsAlgebraic.isAlgebraic _
  have hmem' : algebraMap B L b ∈ Algebra.adjoin K {algebraMap B L θ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg]; exact hmem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem'
  obtain ⟨g, hg⟩ := hmem'
  obtain ⟨e, he0, hmap⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) g
  set ĝ := IsLocalization.integerNormalization (nonZeroDivisors A) g
  refine ⟨e, nonZeroDivisors.ne_zero he0, ?_⟩
  have h1 : algebraMap B L (Polynomial.aeval θ ĝ) = e • algebraMap B L b := by
    have e1 : algebraMap B L (Polynomial.aeval θ ĝ) = Polynomial.aeval (algebraMap B L θ) ĝ :=
      (Polynomial.aeval_algebraMap_apply L θ ĝ).symm
    rw [e1, ← Polynomial.aeval_map_algebraMap K, hmap, ← hg, ← algebraMap_smul K e g, map_smul,
      algebraMap_smul]
    rfl
  have h2 : Polynomial.aeval θ ĝ = e • b := by
    apply IsFractionRing.injective B L
    rw [h1]
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply A B L]
  rw [← h2]
  exact Algebra.adjoin_singleton_eq_range_aeval A θ ▸ ⟨ĝ, rfl⟩

theorem exists_conductor [FiniteDimensional K L] (θ : B)
    (hθ : IntermediateField.adjoin K {algebraMap B L θ} = ⊤) :
    ∃ d : A, d ≠ 0 ∧ ∀ b : B, d • b ∈ Algebra.adjoin A {θ} := by
  classical
  choose d hd0 hd using exists_smul_mem_adjoin (A := A) (K := K) (L := L) θ hθ
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := A) (M := B))
  refine ⟨∏ b ∈ s, d b, Finset.prod_ne_zero_iff.mpr fun b _ => hd0 b, ?_⟩
  set D := ∏ b ∈ s, d b with hD
  let N : Submodule A B :=
    (Algebra.adjoin A {θ}).toSubmodule.comap (LinearMap.lsmul A B D)
  have hsN : (s : Set B) ⊆ N := by
    intro b hb
    show D • b ∈ (Algebra.adjoin A {θ}).toSubmodule
    have : D = d b * ∏ c ∈ s.erase b, d c := (Finset.mul_prod_erase s d hb).symm
    rw [this, mul_comm, mul_smul]
    exact Subalgebra.smul_mem _ (hd b) _
  intro b
  have : b ∈ N := by
    have htop : b ∈ (⊤ : Submodule A B) := trivial
    rw [← hs] at htop
    exact Submodule.span_le.mpr hsN htop
  exact this

end KLOS.Neron.Spec.Proofs

end
