module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentDenseAux

set_option maxSynthPendingDepth 3

/-!
# Spreading out and descent for Ji's theorem (stub; see `blueprint/B-ji.md`)

**Analysis (W-gamma-descent).**

* (D3) density transfer along `k₀ ⊆ k` is true and pure algebra: if `P = Σ cᵢ Pᵢ` with `cᵢ ∈ k`
  `k₀`-linearly independent and `Pᵢ ∈ k₀[x]`, then for `s₀ ∈ V₀(k₀)` we get `Pᵢ(s₀) ∈ k₀`, so
  `P(s₀) = 0` forces all `Pᵢ(s₀) = 0`.  Stated below (`isDenseSet_baseChange`).
* (D1) spreading out `(X, L, V)` over a subfield `k₀` with `Algebra.EssFiniteType ℚ k₀`
  (EGA IV 8) is available in principle; statement deferred because it needs the transport of `V`
  along `baseChange f₀ k ≅ X` via `pullbackGlobalSections` and `Scheme.Modules.Hom.app φ.hom ⊤`.
* (D2) **"`Z(s₀)` `LefschetzGood` over `k₀` ⇒ `Z(s₀)_k` `LefschetzGood` over `k`" is not derivable
  and probably false**: `Cl(X_k) ⊋ Cl(X₀)` in general (Galois-twisted classes, Mordell–Weil
  growth), so torsion kernel over `k₀` says nothing over `k`.  What would be needed:
  (a) the f.g.-field theorem with *geometric* goodness (`LefschetzGood` of the base change to
  `AlgebraicClosure k₀`), (b) invariance of `LefschetzGood` under extension of algebraically
  closed fields (new; Pic-scheme rigidity), (c) `Lefschetz.lefschetzGood_of_baseChange`
  (exists, proved).  Néron over f.g. fields only gives (a) for one finite extension at a time, and
  a countable intersection of dense sets can be empty; Ji avoids this with Lang–Néron over
  algebraically closed bases, Chow trace, and field-locally-thin sets — none in the tree.
-/

@[expose] public noncomputable section

namespace KLOS.Ji

section

variable {k₀ k V₀ V : Type*} [Field k₀] [Field k] [Algebra k₀ k] [AddCommGroup V₀]
  [Module k₀ V₀] [AddCommGroup V] [Module k V]

theorem IsDenseSet.mono {U W : Set V} (h : U ⊆ W) (hU : IsDenseSet (k := k) U) :
    IsDenseSet (k := k) W :=
  fun n b P hP => by
    obtain ⟨v, hv, h'⟩ := hU n b P hP
    exact ⟨v, h hv, h'⟩

/-- (D3) A `k₀`-dense subset of `V₀` stays `k`-dense in `V = k ⊗ V₀`; here `V = k ⊗ V₀` is
witnessed by a `k₀`-basis of `V₀` and a `k`-basis of `V` matched by the semilinear map `ι`. -/
theorem isDenseSet_baseChange {n : ℕ} (b₀ : Module.Basis (Fin n) k₀ V₀)
    (b : Module.Basis (Fin n) k V) (ι : V₀ →ₛₗ[algebraMap k₀ k] V) (hb : ∀ i, ι (b₀ i) = b i)
    {S : Set V₀} (hS : IsDenseSet (k := k₀) S) : IsDenseSet (k := k) (ι '' S) :=
  isDenseSet_baseChange_aux b₀ b ι hb hS

end

end KLOS.Ji

end
