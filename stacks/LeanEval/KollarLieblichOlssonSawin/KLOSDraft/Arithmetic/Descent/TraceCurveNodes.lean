module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceKMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceC4Bridge

set_option maxSynthPendingDepth 3

/-!
# D5b, curve route: the two geometric nodes (see `blueprint/B-descent-LNTb-curve.md`)

* `pointwise_trace` (K, dense form): for a morphism `ψ : V × U ⟶ 𝒥` from a smooth `k`-variety with `ψ(w₀) = 0`,
  every `k`-point value `ψ(w)` is `τ(b)` for a `k`-point `b ∈ B(k)` of the Chow trace.
  Proof: C1 (a smooth projective curve `C̃ ⊃ C°` with a map `C° → V` through `w₀, w`), AV-E's Jacobian
  property over `F = Frac A` for `C̃_F → 𝒥_F` (extension of `ψ|C°_F` is AV-D's curve theorem), spreading
  the resulting hom `Jac(C̃)_F → 𝒥_F` to `Jac(C̃) × U_f` (limit lemma), maximality of `(B, τ)` on `U_f`,
  divisibility of `Jac(C̃)(k)` (N5) to pass from `λ^n = τ h` to `λ(x) = τ(h x')`, and finally that equality
  on `U_f` implies equality on `U` (`𝒥` separated, `U` integral).
* `generic_point_lift` (C4): if `Φ : V × U ⟶ 𝒥` takes every `k`-point of `V` into `τ(B(k))` and `τ` has
  finite generic kernel, then its value at any `Ω`-point of `V` (injective `ω : R → Ω`, `Ω` algebraically
  closed) lies in `τ(B(Ω))`. Proof: the equalizer `Z = {(w,b) | Φ(w) = τ(b)} ⊂ V × B` is closed, surjects on
  `V(k)`, has finite fibres (torsors under the finite `ker τ`), so a component dominates `V` with
  `κ(Z₀)/κ(V)` finite (Chevalley + fibre dimension); embed `κ(Z₀)` in `Ω` over `κ(V)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

/-- **(K) Pointwise trace, dense form.** For `ψ : V × U ⟶ 𝒥` (`V = Spec R` smooth) with `ψ(w₀) = 0` there is a
Zariski dense set `S` of `k`-points of `V` (those joined to `w₀` by a curve, C1 of klos-av-E2:
`exists_dense_curveJoined`) such that `ψ(w) = τ(b)` for some `b ∈ B(k)`, for all `w ∈ S`. -/
theorem pointwise_trace [IsAlgClosed k] [CharZero k] [IsDomain A] [Algebra.Smooth k A]
    (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J)
    (hτ : IsMaxConstantPair' J B τ)
    (R : Type u) [CommRing R] [Algebra k R] [IsDomain R] [Algebra.Smooth k R]
    (ψ : (baseChangeFun k A).obj (Over.mk (specStruct k R)) ⟶ J)
    (ρ₀ : R →ₐ[k] k)
    (h₀ : evalAt (A' := A) ψ
      (constPtsMap (Algebra.ofId k A) (constPtsMap ρ₀ (𝟙 (Over.mk (specStruct k R))))) = 1) :
    ∃ S : Set (R →ₐ[k] k), (∀ f : R, f ≠ 0 → ∃ ρ ∈ S, ρ f ≠ 0) ∧
      ∀ ρ ∈ S, ∃ b : constPts B k,
        evalAt (A' := A) ψ
          (constPtsMap (Algebra.ofId k A) (constPtsMap ρ (𝟙 (Over.mk (specStruct k R))))) =
        evalAt (A' := A) τ (constPtsMap (Algebra.ofId k A) b) :=
  pointwise_trace_split J B τ hτ R ψ ρ₀ h₀

end KLOS.Descent

end
