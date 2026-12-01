module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Conductor and surjectivity on residue fields

Part of leaf 1 of the splitting argument. For a primitive element `ϑ` of a finite extension
and a module-finite `A`-subalgebra `C`, there is a nonzero conductor `d ∈ A` with
`d • C ⊆ A[ϑ]`. At a maximal ideal `n` of `C` not containing `d` with `ϑ ≡ a₀ (mod n)`,
the map `A → C/n` is surjective.

## Main results
* `KLOS.Split.L1.exists_conductor` : existence of the conductor `d ≠ 0`.
* `KLOS.Split.L1.surj_residue` : `A → C ⧸ n` is surjective under the stated hypotheses.
-/

@[expose] public noncomputable section

open Classical

namespace KLOS.Split.L1

theorem exists_conductor {A M : Type*} [CommRing A] [IsDomain A] [Field M] [Algebra A M]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K M] [IsScalarTower A K M]
    (C : Subalgebra A M) [Module.Finite A C] (ϑ : M) (hϑC : ϑ ∈ C)
    (hϑ : IntermediateField.adjoin K {ϑ} = ⊤) :
    ∃ d : A, d ≠ 0 ∧ ∀ x ∈ C, ∃ y ∈ Algebra.adjoin A {ϑ}, algebraMap A M d * x = y := by
  have hint : IsIntegral A ϑ := by
    have : IsIntegral A (⟨ϑ, hϑC⟩ : C) := Algebra.IsIntegral.isIntegral _
    simpa using this.map C.val
  have halg : IsAlgebraic K ϑ := (hint.tower_top (R := A) (A := K)).isAlgebraic
  have hmem : ∀ x : M, x ∈ Algebra.adjoin K {ϑ} := by
    intro x
    have : x ∈ (IntermediateField.adjoin K {ϑ}).toSubalgebra := by
      rw [hϑ]; trivial
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg] at this
  have h1 : ∀ x : M, ∃ d : A, d ≠ 0 ∧ algebraMap A M d * x ∈ Algebra.adjoin A {ϑ} := by
    intro x
    refine Algebra.adjoin_induction (p := fun x _ => ∃ d : A, d ≠ 0 ∧
      algebraMap A M d * x ∈ Algebra.adjoin A {ϑ}) ?_ ?_ ?_ ?_ (hmem x)
    · intro y hy
      refine ⟨1, one_ne_zero, ?_⟩
      rw [Set.mem_singleton_iff.mp hy]; simpa using Algebra.self_mem_adjoin_singleton A ϑ
    · intro q
      obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) q
      refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
      have : algebraMap A M b * algebraMap K M q = algebraMap A M a := by
        simp only at h
        rw [mul_comm, IsScalarTower.algebraMap_apply A K M b, IsScalarTower.algebraMap_apply A K M a,
          ← h, map_mul]
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    · rintro x y _ _ ⟨d1, h1, hx⟩ ⟨d2, h2, hy⟩
      refine ⟨d1 * d2, mul_ne_zero h1 h2, ?_⟩
      have : algebraMap A M (d1 * d2) * (x + y) =
          algebraMap A M d2 * (algebraMap A M d1 * x) + algebraMap A M d1 * (algebraMap A M d2 * y) := by
        simp only [map_mul]; ring
      rw [this]
      exact add_mem (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hx)
        (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hy)
    · rintro x y _ _ ⟨d1, h1, hx⟩ ⟨d2, h2, hy⟩
      refine ⟨d1 * d2, mul_ne_zero h1 h2, ?_⟩
      have : algebraMap A M (d1 * d2) * (x * y) =
          (algebraMap A M d1 * x) * (algebraMap A M d2 * y) := by
        simp only [map_mul]; ring
      rw [this]
      exact Subalgebra.mul_mem _ hx hy
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := C)
  choose D hD0 hD using fun g : C => h1 (g : M)
  refine ⟨∏ g ∈ s, D g, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun g _ => hD0 g
  · intro x hx
    refine ⟨_, ?_, rfl⟩
    have key : ∀ c : C, algebraMap A M (∏ g ∈ s, D g) * (c : M) ∈ Algebra.adjoin A {ϑ} := by
      intro c
      have hc : c ∈ Submodule.span A (s : Set C) := by rw [hs]; trivial
      induction hc using Submodule.span_induction with
      | mem g hg =>
        rw [← Finset.mul_prod_erase s D hg, map_mul, mul_comm (algebraMap A M (D g)), mul_assoc]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hD g)
      | zero => simp
      | add u v _ _ hu hv => simpa [mul_add] using add_mem hu hv
      | smul a u _ hu =>
        have : algebraMap A M (∏ g ∈ s, D g) * ((a • u : C) : M) =
            algebraMap A M a * (algebraMap A M (∏ g ∈ s, D g) * (u : M)) := by
          simp [Algebra.smul_def]; ring
        rw [this]; exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hu
    exact key ⟨x, hx⟩

theorem surj_residue {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] (ϑ : C) (d : A)
    (hd : ∀ x : C, ∃ y ∈ Algebra.adjoin A {ϑ}, algebraMap A C d * x = y) (n : Ideal C)
    [n.IsMaximal] (a₀ : A) (hϑ : ϑ - algebraMap A C a₀ ∈ n) (hdn : algebraMap A C d ∉ n) :
    Function.Surjective (algebraMap A (C ⧸ n)) := by
  letI : Field (C ⧸ n) := Ideal.Quotient.field n
  let S : Subalgebra A C := (Algebra.ofId A (C ⧸ n)).range.comap
    (Ideal.Quotient.mkₐ A n)
  have hS : Algebra.adjoin A {ϑ} ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    show Ideal.Quotient.mkₐ A n ϑ ∈ (Algebra.ofId A (C ⧸ n)).range
    refine ⟨a₀, ?_⟩
    have := (Ideal.Quotient.eq).mpr hϑ
    simpa [Algebra.ofId_apply] using this.symm
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hd0 : (Ideal.Quotient.mk n (algebraMap A C d)) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨x', hx'⟩ := Ideal.Quotient.mk_surjective
    ((Ideal.Quotient.mk n (algebraMap A C d))⁻¹ * Ideal.Quotient.mk n x)
  obtain ⟨y, hy, hyx⟩ := hd x'
  have : Ideal.Quotient.mk n x = Ideal.Quotient.mk n y := by
    rw [← hyx, map_mul, hx', ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  have hyS := hS hy
  obtain ⟨a, ha⟩ := hyS
  refine ⟨a, ?_⟩
  rw [this]
  simpa [Algebra.ofId_apply] using ha

end KLOS.Split.L1

end
