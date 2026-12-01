module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.TwoIndep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.GeomIntegral.Main

set_option maxSynthPendingDepth 3

/-!
# `open_isPair`: the two Bertini-type inputs (function-field level)

Fix `X` normal projective variety over `k` (char `0`, `k` algebraically closed in `K(X)`) of
dimension `d + 1 ≥ 2`, a basis-ample divisor `A`, a closed regular point `x₀`, and for `m ≫ 0`
`V = V_m(x₀) ⊂ L k (mA)`, the sections of `𝒪(mA)` vanishing at `x₀`.

* `exists_two_independent` (`dim V_m(x₀) ≥ 2`, `m ≫ 0`): needed for any pair to exist.
  Proof idea: `A` ample, so `h⁰(mA) → ∞` (Serre / Hilbert polynomial or elementary via
  `IsBasisAmple`), while `V_m(x₀) ⊂ L(mA)` has codimension `≤ [κ(x₀):k]` (evaluation at `x₀`).
* `exists_open_geomIntegral` (book 10.1.16 for `Z = X`, `W = {x₀}`, items (1),(2); same proof as
  `FreshPair.exists_open_member` / `bertini_member_scheme'`, with `vanishingSections` for
  `W = closure {x₀}` and `Tuple.exists_isGeneral_good` with `P = {x₀}`, `c = 1`): for `s` in a
  nonempty Zariski open of `V`, `div s + mA = [Y]` for a geometrically integral prime divisor `Y`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- **`dim V_m(x₀) ≥ 2`** for `m ≫ 0`. -/
theorem exists_two_independent [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ s ∈ V, ∃ t ∈ V, LinearIndependent k ![s, t] :=
  two_indep_aux hX d hdX A hA x₀ hcl

/-- **Bertini: a general section of `𝒪(mA)` vanishing at `x₀` cuts a geometrically integral
prime divisor.** -/
theorem exists_open_geomIntegral [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (A : Div X) (hA : IsBasisAmple X A) (x₀ : X)
    (hcl : IsClosed ({x₀} : Set X)) (hreg : IsRegularLocalRing (X.presheaf.stalk x₀)) :
    letI := functionFieldAlgebra f
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ V : Submodule k X.functionField,
      IsVan k (m • A) x₀ V → ∃ O : Set V, IsZariskiOpen (k := k) O ∧ O.Nonempty ∧
        ∀ g ∈ O, (g : X.functionField) ≠ 0 ∧ ∃ Y : CodimOne X, IsGeomIntegralDiv f Y ∧
          divisorOf (g : X.functionField) + m • A = Div.ofSet {Y} :=
  exists_open_geomIntegral_aux hX d hd1 hdX A hA x₀ hcl

end KLOS.NicePencil.IsPairProof

end
