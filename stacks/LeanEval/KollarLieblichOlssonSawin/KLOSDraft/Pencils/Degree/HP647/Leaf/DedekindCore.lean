module

public import Mathlib.NumberTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Fundamental identity with a single prime of degree one

If a Dedekind extension `S/R` has a unique nonzero prime `P` with `e = f = 1` over a maximal
ideal `p`, then `[L : K] = 1`.
-/

@[expose] public noncomputable section

namespace KLOS.HP647.Leaf

open Ideal

theorem finrank_eq_one_of_unique_prime {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsDedekindDomain R] [IsDedekindDomain S] {K L : Type*} [Field K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L] [Algebra K L]
    [Algebra R L] [IsScalarTower R S L] [IsScalarTower R K L] [Module.Finite R S]
    {p : Ideal R} [p.IsMaximal] (hp0 : p ≠ ⊥) (P : Ideal S) [hPp : P.IsPrime] (hP0 : P ≠ ⊥)
    (huniq : ∀ Q : Ideal S, Q.IsPrime → Q ≠ ⊥ → Q = P)
    (hle : p.map (algebraMap R S) ≤ P) (hnle : ¬ p.map (algebraMap R S) ≤ P ^ 2)
    (hres : ∀ s : S, ∃ c : R, algebraMap R S c - s ∈ P) :
    Module.finrank K L = 1 := by
  have hinj : Function.Injective (algebraMap R S) :=
    algebraMap_injective_of_field_isFractionRing R S K L
  have hcomap : P.comap (algebraMap R S) = p := by
    haveI : (P.comap (algebraMap R S)).IsPrime := Ideal.comap_isPrime _ _
    have hp1 : p ≤ P.comap (algebraMap R S) := by
      rw [← Ideal.map_le_iff_le_comap]; exact hle
    exact ((Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.ne_top inferInstance) hp1)).symm
  rw [← Ideal.sum_ramification_inertia S K L hp0]
  have hmap0 : p.map (algebraMap R S) ≠ ⊥ := by
    intro h
    apply hp0
    rw [Ideal.map_eq_bot_iff_of_injective hinj] at h
    exact h
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  haveI : Module.IsTorsionFree R S := inferInstance
  have hset : IsDedekindDomain.primesOverFinset p S = {P} := by
    ext Q
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp0 S, Finset.mem_singleton]
    constructor
    · rintro ⟨hQp, hQl⟩
      refine huniq Q hQp ?_
      rintro rfl
      apply hp0
      have := hQl.over
      change p = Ideal.comap (algebraMap R S) ⊥ at this
      rw [Ideal.comap_bot_of_injective _ hinj] at this
      exact this
    · rintro rfl
      exact ⟨hPp, ⟨hcomap.symm⟩⟩
  rw [hset, Finset.sum_singleton]
  have he : p.ramificationIdx' P = 1 := by
    apply ramificationIdx_spec
    · simpa using hle
    · simpa using hnle
  have hf : p.inertiaDeg' P = 1 := by
    unfold Ideal.inertiaDeg'
    rw [dif_pos hcomap]
    haveI : P.IsMaximal := Ideal.IsPrime.isMaximal hPp hP0
    haveI : (P.comap (algebraMap R S)).IsMaximal := hcomap ▸ inferInstance
    letI := Ideal.Quotient.field p
    letI := Ideal.Quotient.field P
    letI : Algebra (R ⧸ p) (S ⧸ P) := Ideal.Quotient.algebraQuotientOfLEComap hcomap.ge
    rw [finrank_eq_one_iff']
    refine ⟨1, one_ne_zero, fun w => ?_⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨c, hc⟩ := hres s
    refine ⟨Ideal.Quotient.mk p c, ?_⟩
    rw [Algebra.smul_def, mul_one]
    change Ideal.Quotient.mk P (algebraMap R S c) = _
    exact (Ideal.Quotient.eq.mpr (by simpa using hc))
  rw [he, hf]
