import Mathlib
import LeanEval.Chowla.ChowlaDraft.EventualDirichletTraceBound
import LeanEval.Chowla.ChowlaDraft.FiniteExtensionSplitting
import LeanEval.Chowla.ChowlaDraft.SquarefreeCharacterExponent
import LeanEval.Chowla.ChowlaDraft.SquarefreeDirichletReciprocal

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Squarefree inverse-root bound from norm traces

The norm-polynomial trace estimate over large square fields, its application along fixed even canonical splitting extensions, and its consequence: the exact squarefree inverse-root bound.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The literal large-square-field norm-polynomial trace estimate used below. -/
def SquarefreeNormTraceEstimate : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] [Fintype E] [CharP E p]
    (C : F[X]), C.Monic → Squarefree C → ∀ (χ : MulChar (AdjoinRoot C) ℂ), χ≠1 →
    ∀ r : ℕ, (C.map (algebraMap F E)).Splits → orderOf χ ∣ Nat.card E-1 →
    Nat.card E=(p^r)^2 → (orderOf χ^3*C.natDegree+3)^2< p^r →
    ‖∑ x : E, χ (AdjoinRoot.mk C (normLinearPolynomial F E x))‖ ≤
      ((2*(orderOf χ^3*C.natDegree+1)+1+C.natDegree : ℕ) : ℝ)*(p^r : ℕ)

/-- The literal trace estimate applies along actual fixed even canonical splitting extensions. -/
theorem squarefree_normTrace_canonical_extension_bound (hbound : SquarefreeNormTraceEstimate F p)
    {C : F[X]} (hC : C.Monic) (hsC : Squarefree C) (χ : MulChar (AdjoinRoot C) ℂ) (hχ : χ≠1)
    (n : ℕ) [NeZero n] [NeZero (orderOf χ)]
    (hlarge : (orderOf χ^3*C.natDegree+3)^2 <
      (Nat.card F)^(Module.finrank F C.SplittingField*Nat.totient (orderOf χ)*n)) :
    ‖∑' x : FiniteField.Extension F p (canonicalExtensionStep F C (orderOf χ)*n),
      χ (AdjoinRoot.mk C (normLinearPolynomial F
        (FiniteField.Extension F p (canonicalExtensionStep F C (orderOf χ)*n)) x))‖ ≤
      ((2*(orderOf χ^3*C.natDegree+1)+1+C.natDegree : ℕ) : ℝ)*
        (Real.sqrt (Nat.card F : ℝ))^(canonicalExtensionStep F C (orderOf χ)*n) := by
  let E := FiniteField.Extension F p (canonicalExtensionStep F C (orderOf χ)*n)
  let := Fintype.ofFinite E
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let := ZMod.algebra F p
  let d := Module.finrank F C.SplittingField*Nat.totient (orderOf χ)*n
  have hF : Nat.card F=p^(Module.finrank (ZMod p) F) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  have hr : p^(Module.finrank (ZMod p) F*d)=(Nat.card F)^d := by rw [pow_mul,←hF]
  have hcop : Nat.Coprime (Nat.card F) (orderOf χ) := by
    rw [hF]
    exact (characteristic_coprime_orderOf_squarefree_mulChar (p := p) hC hsC χ).pow_left _
  have hE : Nat.card E=(p^(Module.finrank (ZMod p) F*d))^2 := by
    rw [hr]
    exact card_canonicalExtension_progression_square F p C (orderOf χ) n
  have ht := hbound E C hC hsC χ hχ (Module.finrank (ZMod p) F*d)
    (splits_canonicalExtension_progression F p C (orderOf χ) n)
    (dvd_card_sub_one_canonicalExtension_progression F p C (orderOf χ) n hcop)
    hE (by simpa only [hr] using hlarge)
  rw [tsum_fintype]
  change ‖∑ x : E, _‖ ≤ _
  have hs : canonicalExtensionStep F C (orderOf χ)*n=2*d := by
    dsimp [canonicalExtensionStep,d]
    ring
  have hsqrt : (Real.sqrt (Nat.card F : ℝ))^(canonicalExtensionStep F C (orderOf χ)*n)=
      ((Nat.card F)^d : ℕ) := by
    rw [hs,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _),←Nat.cast_pow]
  rw [hsqrt]
  simpa only [hr] using ht

/-- Eventual literal normtrace estimates imply the exact squarefree inverse-root bound. -/
theorem squarefreeDirichletRootNormBound_of_normTraceEstimate
    (hbound : SquarefreeNormTraceEstimate F p) : PolynomialSquarefreeDirichletRootNormBound F := by
  intro C hC hsC χ hχ
  let m := orderOf χ
  have hm : 0< m := polynomial_mulChar_orderOf_pos hC χ
  let : NeZero m := NeZero.of_pos hm
  let h := Module.finrank F C.SplittingField*Nat.totient m
  have hh : 0< h := Nat.mul_pos Module.finrank_pos (Nat.totient_pos.mpr hm)
  have hs : 0< canonicalExtensionStep F C m := canonicalExtensionStep_pos F C hm
  have hq : 1< Nat.card F := by
    let := Fintype.ofFinite F
    simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := F))
  rw [←Real.sqrt_eq_rpow]
  apply polynomialDirichlet_inverse_root_norm_of_eventual_normTrace_bound p hC hχ hs
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))
  refine ⟨((2*(m^3*C.natDegree+1)+1+C.natDegree : ℕ) : ℝ),Nat.cast_nonneg _,
    (m^3*C.natDegree+3)^2,?_⟩
  intro n hn hnpos
  let : NeZero n := NeZero.of_pos hnpos
  have hle : n≤ h*n := by nlinarith
  exact squarefree_normTrace_canonical_extension_bound F p hbound hC hsC χ hχ n
    ((hn.trans hle).trans_lt (Nat.lt_pow_self hq))

end
end ChowlaAndTwinPrimeOverFqT
