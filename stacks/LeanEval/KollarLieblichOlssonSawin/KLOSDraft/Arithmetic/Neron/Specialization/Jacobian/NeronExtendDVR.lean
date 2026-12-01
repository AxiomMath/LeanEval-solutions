module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Basic

set_option maxSynthPendingDepth 3

/-!
# A noetherian local domain whose maximal ideal is `(π)` with `(π)` prime is a DVR

Used for the local rings of an abelian scheme over a Dedekind domain at the generic point of a
special fibre.
-/

@[expose] public section

open IsLocalRing

theorem isDiscreteValuationRing_of_isPrime_span {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] (hdim : ringKrullDim R ≤ 1) {π : R}
    (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0) (hp : (Ideal.span {π}).IsPrime) :
    IsDiscreteValuationRing R := by
  have hm : maximalIdeal R = Ideal.span {π} := by
    by_contra hne
    have hlt : Ideal.span {π} < maximalIdeal R :=
      lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).2 hπ) (Ne.symm hne)
    have h0 : (⊥ : Ideal R) < Ideal.span {π} :=
      bot_lt_iff_ne_bot.2 (by simpa using hπ0)
    have h1 := Ideal.height_strict_mono_of_isPrime_of_isPrime h0
    have h2 := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
    have h3 : (maximalIdeal R).height ≤ 1 := by
      have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
      have h4 : (((maximalIdeal R).height : ℕ∞) : WithBot ℕ∞) ≤ 1 := by rw [h]; exact hdim
      exact_mod_cast h4
    have ha : 0 < (Ideal.span {π}).height := lt_of_le_of_lt zero_le h1
    have hb : 1 < (maximalIdeal R).height := lt_of_le_of_lt (Order.one_le_iff_pos.2 ha) h2
    exact absurd h3 (not_le.2 hb)
  have hpr : (maximalIdeal R).IsPrincipal := ⟨⟨π, by rw [hm]⟩⟩
  have h := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 5 1
  haveI : IsPrincipalIdealRing R := h.mp hpr
  exact { not_a_field' := by rw [hm]; simpa using hπ0 }
