module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Step A (book 6.4.7), part 1: the field `k(t/s)` has transcendence degree one
-/

@[expose] public noncomputable section

open IntermediateField

namespace KLOS.StepA

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem transcendental_div (hk : ∀ a : K, IsAlgebraic k a → a ∈ Set.range (algebraMap k K))
    {s t : K} (hli : LinearIndependent k ![s, t]) : Transcendental k (t / s) := by
  intro halg
  obtain ⟨c, hc⟩ := hk _ halg
  have hs : s ≠ 0 := by
    intro h
    have := hli.ne_zero 0
    simp [h] at this
  have : t = c • s := by
    rw [Algebra.smul_def, hc]
    field_simp
  have h2 := LinearIndependent.pair_iff.1 hli (-c) 1 (by simp [this]) 
  simp at h2

theorem trdeg_adjoin_simple {u : K} (hu : Transcendental k u) :
    Algebra.trdeg k (IntermediateField.adjoin k {u}) = 1 := by
  set F := IntermediateField.adjoin k {u} with hF
  have hmem : u ∈ F := IntermediateField.subset_adjoin k {u} rfl
  let uF : F := ⟨u, hmem⟩
  have huF : Transcendental k uF :=
    (transcendental_algebraMap_iff (R := k) (S := F) (A := K) (a := uF)
      (algebraMap F K).injective).1 hu
  let x : Unit → F := fun _ => uF
  have hind : AlgebraicIndependent k x := algebraicIndependent_unique_type_iff.2 huF
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F := by
    have hrange : Set.range x = {uF} := by
      ext z; simp [x]
    rw [hrange]
    refine ⟨fun f => ?_⟩
    have e : ∀ p : Polynomial k, ((Polynomial.aeval uF p : F) : K) = Polynomial.aeval u p :=
      fun p => (Polynomial.aeval_algHom_apply F.val uF p).symm
    obtain ⟨r, q, hrq⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (α := u) f.1).1 f.2
    by_cases hq : Polynomial.aeval u q = 0
    · have : f = 0 := by
        apply Subtype.val_injective
        simp [hrq, hq]
      rw [this]; exact isAlgebraic_zero
    have hq' : Polynomial.aeval uF q ≠ 0 := by
      intro h
      apply hq
      rw [← e, h]; rfl
    have hqA : Polynomial.aeval uF q ∈ Algebra.adjoin k {uF} :=
      Polynomial.aeval_mem_adjoin_singleton k uF
    have hrA : Polynomial.aeval uF r ∈ Algebra.adjoin k {uF} :=
      Polynomial.aeval_mem_adjoin_singleton k uF
    have hfq : f * Polynomial.aeval uF q = Polynomial.aeval uF r := by
      apply Subtype.val_injective
      simp only [IntermediateField.coe_mul, e]
      rw [hrq]; field_simp
    refine ⟨Polynomial.C ⟨_, hqA⟩ * Polynomial.X - Polynomial.C ⟨_, hrA⟩, ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, if_neg one_ne_zero,
        sub_zero, Polynomial.coeff_zero] at this
      exact hq' (congrArg Subtype.val this)
    · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
      show (Polynomial.aeval uF q) * f - Polynomial.aeval uF r = 0
      rw [mul_comm, hfq, sub_self]
  have hb : IsTranscendenceBasis k x :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨hind, halg⟩
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this.symm

end KLOS.StepA

end
