module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The Kummer sum over the fibre curve `C°` (definitions only; split out of `FibreEuler.lean` so that
the
curve trace formula `CurveSheaf/PointSum.lean` can use it)
-/

@[expose] public noncomputable section

namespace DirichletWeylBound.CharSum.CurveEuler

open DirichletWeylBound.CharSum.Assembly

variable {p : ℕ} [Fact p.Prime]

/-- The three unit factors `w, w-1, y w - 1` on `C°`. -/
def curveFactor {K : Type*} [Field K] (y w : K) : Fin 3 → K := ![w, w - 1, y * w - 1]

open scoped Classical in
/-- The Kummer sum of a triple of characters over the fibre curve (point counts of the rank-1 Kummer
sheaf on `C°` over `𝔽_{p^{Nn}}`). -/
def curveSum (cs : Fin 3 → MulChar (ZMod p) ℂ) {N : ℕ} (x : GaloisField p N)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) (n : ℕ) : ℂ :=
  if h : 1 ≤ n then
    haveI : Fintype (GaloisField p (N * n)) := Fintype.ofFinite _
    ∑ w : GaloisField p (N * n), ∏ i : Fin 3, liftChar (cs i) (N * n) (curveFactor (φ n h x) w i)
  else 0

end DirichletWeylBound.CharSum.CurveEuler
