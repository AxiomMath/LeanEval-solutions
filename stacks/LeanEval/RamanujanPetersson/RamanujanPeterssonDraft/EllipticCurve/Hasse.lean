module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Defs
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Hasse.Sequence
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Hasse.FrobCount
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Hasse.ShortNF

set_option maxSynthPendingDepth 3

/-!
# Hasse's theorem

Manin's elementary proof (cf. Chahal–Soomro–Top, Husemoller), written from scratch for Mathlib's
Weierstrass group law, in characteristic `≠ 2, 3` (all that is needed downstream).
See `Hasse/` for the chain of lemmas: let `W : y² = x³ + a x + b` over `F`, `d = T³ + aT + b`,
`E_d` the twist over `F(T)`, `P₀ = (T, √d)`, `Ψ` its Frobenius image, `ht` the degree of the
`x`-coordinate. Then `ht (m Ψ - n P₀)` is a quadratic form `q m² - a_W m n + n²` (parallelogram
law), nonnegative, hence `a_W² ≤ 4q`.
-/

@[expose] public section

namespace RamanujanPetersson

open Hasse

/-- **Node H1 (Hasse).** For an elliptic curve over a finite field `F` of characteristic
`≠ 2, 3`, `a_W² ≤ 4 #F`. -/
theorem traceFrob_sq_le {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (W : WeierstrassCurve F) [W.IsElliptic] : traceFrob W ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  classical
  obtain ⟨a, b, hΔ, hN⟩ := exists_short h2 h3 W
  have hq : Odd (Fintype.card F) := Nat.odd_iff.mpr <| FiniteField.odd_card_of_char_ne_two fun h => h2 (by
    haveI : CharP F 2 := ringChar.of_eq h
    simpa using CharP.cast_eq_zero F 2)
  have hq3 : 3 ≤ Fintype.card F := by
    have := Fintype.one_lt_card (α := F)
    obtain ⟨k, hk⟩ := hq
    omega
  haveI : (shortCurve a b).IsElliptic := shortCurve_isElliptic a b h2 hΔ
  haveI : (twist a b).IsElliptic := twist_isElliptic a b h2 hΔ
  have key := sq_le_of_ht_Psi_sub a b h2 hΔ hq _
    (ht_Psi_sub_eq_natCard a b h2 h3 hΔ hq hq3)
  have : traceFrob W = (Fintype.card F : ℤ) + 1 - (Nat.card (shortCurve a b).toAffine.Point : ℤ) := by
    rw [traceFrob, hN]
  rw [this]
  exact key

end RamanujanPetersson
