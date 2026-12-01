module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Main

set_option maxSynthPendingDepth 3

/-!
# A function with a single pole (EXTERNAL: Riemann–Roch for function fields of one variable)

For a function field `F/k` of transcendence degree one and a place `V`, there is a nonconstant
`f ∈ F` regular at every place other than `V`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Rat

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- **EXTERNAL (Riemann–Roch, lower bound).** (`F/k` finitely generated, necessarily: false for e.g. `F = \overline{k(t)}`.) For a place `V` of `F/k` (`trdeg_k F = 1`) there is a
transcendental `f ∈ F` lying in every other place, i.e. a nonconstant function whose only pole is
at `V`. Proof sketch: for a divisor `D' = N·(pole divisor of a nonconstant `t`) ≥ m·V`, one has
`ℓ(mV) ≥ ℓ(D') − deg(D' − mV) ≥ m deg V − c` (using `ℓ(D' ) ≥ N [F:k(t)] − c` from the integral
closure of `k[t]` and `ℓ(E+P) ≤ ℓ(E) + deg P`); for `m ≫ 0` `L(mV)` contains a nonconstant `f`. -/
theorem exists_single_pole (hfg : (⊤ : IntermediateField k F).FG) (htr : Algebra.trdeg k F = 1) (V : ValuationSubring F) (hV0 : V ≠ ⊤)
    (hk : ∀ a : k, algebraMap k F a ∈ V) :
    ∃ f : F, Transcendental k f ∧ ∀ V' : ValuationSubring F, V' ≠ ⊤ →
      (∀ a : k, algebraMap k F a ∈ V') → V' ≠ V → f ∈ V' :=
  RR.exists_single_pole_aux hfg htr V hV0 hk

end KLOS.Rat

end
