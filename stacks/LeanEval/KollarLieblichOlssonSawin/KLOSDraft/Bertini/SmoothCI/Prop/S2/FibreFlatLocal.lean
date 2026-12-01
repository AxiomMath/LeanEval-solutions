module

public import StacksFrontier.RingTheory.Depth.FlatLocalDimension
public import StacksFrontier.RingTheory.Depth.FlatLocalHom
public import StacksFrontier.RingTheory.Depth.AlgebraMap
public import StacksFrontier.RingTheory.Depth.RingEquiv
public import StacksFrontier.RingTheory.CohenMacaulay.Defs

set_option maxSynthPendingDepth 3

/-!
# Numerics for a flat local homomorphism with Cohen–Macaulay source

For a flat local homomorphism `A → B` of Noetherian local rings with `A` Cohen–Macaulay and
`F = B / m_A B`, the inequality `min (dim A + 2, dim B) ≤ depth B` implies
`min (2, dim F) ≤ depth F`, because `depth B = depth A + depth F`, `dim B = dim A + dim F`
and `depth A = dim A` is a finite number.
-/

@[expose] public noncomputable section

open IsLocalRing

namespace KLOS.Bertini.SmoothCI.S2.FibreFlatLocal

theorem enat_cancel (n : ℕ) (x y : WithBot ℕ∞) (h : (n : WithBot ℕ∞) + x ≤ (n : WithBot ℕ∞) + y)
    (hx : x ≠ ⊥) : x ≤ y := by
  induction y with
  | bot =>
    rw [WithBot.add_bot] at h
    exact absurd (le_bot_iff.mp h) (by
      induction x with
      | bot => exact absurd rfl hx
      | coe a => rw [← WithBot.coe_natCast, ← WithBot.coe_add]; exact WithBot.coe_ne_bot)
  | coe b =>
    induction x with
    | bot => exact absurd rfl hx
    | coe a =>
      rw [← WithBot.coe_natCast, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
      rw [WithBot.coe_le_coe]
      by_cases hn : (n : ℕ∞) = ⊤
      · exact absurd hn (ENat.natCast_ne_top n)
      · exact (ENat.add_le_add_iff_left hn).mp h

section
open Stacks.FlatLocalDimension

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [Module.Flat A B]

/-- Depth is additive along `A → B`, for the fibre as a local ring. -/
theorem depth_eq_add (F : Type*) [CommRing F] [IsLocalRing F] (e : F ≃+* B ⧸ closedFibreIdeal A B) :
    Module.depth B (maximalIdeal B) B = Module.depth A (maximalIdeal A) A +
      Module.depth F (maximalIdeal F) F := by
  rw [Module.depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal A B]
  congr 1
  have hsurj : Function.Surjective (algebraMap B (B ⧸ closedFibreIdeal A B)) :=
    Ideal.Quotient.mk_surjective
  rw [Module.depth_eq_depth_map_algebraMap hsurj (maximalIdeal B)
    (B ⧸ closedFibreIdeal A B)]
  have hm : (maximalIdeal B).map (algebraMap B (B ⧸ closedFibreIdeal A B)) =
      maximalIdeal (B ⧸ closedFibreIdeal A B) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ hsurj
  rw [hm]
  exact (Module.depth_self_eq_of_ringEquiv e).symm

theorem min_two_le_depth_fibre (hCM : Module.IsMaximalCohenMacaulay A A)
    (F : Type*) [CommRing F] [IsLocalRing F] (e : F ≃+* B ⧸ closedFibreIdeal A B)
    (h : ¬ ((Module.depth B (maximalIdeal B) B : ℕ∞) : WithBot ℕ∞) <
      min (ringKrullDim A + 2) (ringKrullDim B)) :
    min ((2 : ℕ) : WithBot ℕ∞) (ringKrullDim F) ≤
      ((Module.depth F (maximalIdeal F) F : ℕ∞) : WithBot ℕ∞) := by
  have hdim : ringKrullDim B = ringKrullDim A + ringKrullDim F := by
    rw [ringKrullDim_eq_add_ringKrullDim_closedFibre_of_flat (R := A) (S := B),
      ringKrullDim_eq_of_ringEquiv e]
  have hdep := depth_eq_add F e
  have hCM' : ((Module.depth A (maximalIdeal A) A : ℕ∞) : WithBot ℕ∞) = ringKrullDim A := hCM
  have hAne : Module.depth A (maximalIdeal A) A ≠ ⊤ := by
    intro ht
    have hlt : ringKrullDim A < ⊤ := ringKrullDim_lt_top
    rw [ht] at hCM'
    rw [← hCM'] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hAne
  have hdA : ringKrullDim A = (n : WithBot ℕ∞) := by
    rw [← hCM', ← hn]; rfl
  haveI : Nontrivial F := e.toEquiv.nontrivial
  have hd : ringKrullDim F ≠ ⊥ := (ringKrullDim_nonneg_of_nontrivial).trans_lt'
    (by exact WithBot.bot_lt_coe 0) |>.ne'
  rw [not_lt, hdim, hdA] at h
  have hdB : ((Module.depth B (maximalIdeal B) B : ℕ∞) : WithBot ℕ∞) =
      (n : WithBot ℕ∞) + ((Module.depth F (maximalIdeal F) F : ℕ∞) : WithBot ℕ∞) := by
    rw [hdep, ← hn]; push_cast; rfl
  rw [hdB] at h
  have : (n : WithBot ℕ∞) + min ((2 : ℕ) : WithBot ℕ∞) (ringKrullDim F) ≤
      (n : WithBot ℕ∞) + ((Module.depth F (maximalIdeal F) F : ℕ∞) : WithBot ℕ∞) := by
    refine le_trans (le_of_eq ?_) h
    rw [← min_add_add_left]
    congr 1
  exact enat_cancel n _ _ this (lt_min (WithBot.bot_lt_coe _) (bot_lt_iff_ne_bot.mpr hd)).ne'

end

end KLOS.Bertini.SmoothCI.S2.FibreFlatLocal

end
