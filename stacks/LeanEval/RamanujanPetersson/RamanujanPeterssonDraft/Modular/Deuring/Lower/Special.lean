module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Bridge.Basic
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular

set_option maxSynthPendingDepth 3

/-!
# Traces over extensions of a curve with trace `0` over `F_p` (node L-SS3)

If `E/F_p` has trace `0`, then over `F_{p^{2m}}` the trace is `2 (-p)^m`
(`t₀ = 2`, `t₁ = 0`, `t_{n+2} = -p t_n`).
-/

@[expose] public section

open TauCeti TauCeti.Isogeny

namespace RamanujanPetersson.SS3

theorem traceFrob_ext_of_trace_zero (p : ℕ) [hp : Fact p.Prime] (A B : ZMod p)
    (hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    (htr : traceFrob (shortW A B) = 0)
    (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E] (m : ℕ)
    (hE : Module.finrank (ZMod p) E = 2 * m) :
    traceFrob (shortW (algebraMap (ZMod p) E A) (algebraMap (ZMod p) E B)) = 2 * (-(p : ℤ)) ^ m := by
  classical
  haveI : (shortW A B).IsElliptic := shortW_isElliptic h2 A B hAB
  set W : WeierstrassCurve.Affine (ZMod p) := (shortW A B).toAffine with hW
  have h1 : W.frobeniusTrace = 0 := by
    rw [hW, ← traceFrob_eq_frobeniusTrace]; exact htr
  have hq : (Nat.card (ZMod p) : ℤ) = p := by simp
  have key : ∀ k : ℕ, W.frobeniusPowTrace (2 * k) = 2 * (-(p : ℤ)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := WeierstrassCurve.frobeniusPowTrace_add_two W (2 * k)
      rw [h1, hq, zero_mul, zero_sub, ih] at this
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, this, pow_succ]
      ring
  have hfin := WeierstrassCurve.frobeniusPowTrace_finrank W E
  rw [hE, key] at hfin
  have e : (shortW A B).map (algebraMap (ZMod p) E) =
      shortW (algebraMap (ZMod p) E A) (algebraMap (ZMod p) E B) := by
    ext <;> simp [shortW]
  haveI : (shortW (algebraMap (ZMod p) E A) (algebraMap (ZMod p) E B)).IsElliptic := by
    rw [← e]; infer_instance
  rw [traceFrob_eq_frobeniusTrace, hfin, ← e]
  rfl

end RamanujanPetersson.SS3
