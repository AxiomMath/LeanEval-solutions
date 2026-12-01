module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.RingHom.Unramified

set_option maxSynthPendingDepth 3

/-!
# Algebraic set-up for the Bertini theorem (KLOS EF-13)

The "chart" situation: a `k`-algebra `R`, a family `g : ι → R` and an index `j` with `g j` a unit.
Then `uᵢ = gᵢ / gⱼ` are the affine coordinates of the point `(gᵢ)` of `ℙ^N` in the chart `Tⱼ ≠ 0`, and
`ChartUnramified` says that `Spec R → 𝔸^N_k` given by the `uᵢ` (`i ≠ j`) is formally unramified —
the algebraic shadow of "`ν : Z → ℙ^N` is an immersion" (an immersion is unramified).
-/

@[expose] public noncomputable section

universe u

namespace KLOS

open scoped TensorProduct

variable (k : Type u) {R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {ι : Type} [DecidableEq ι]

/-- The `k`-algebra map `k[Tᵢ : i ≠ j] → R`, `Tᵢ ↦ gᵢ / gⱼ`. -/
def chartMap (g : ι → R) (j : ι) (hj : IsUnit (g j)) : MvPolynomial {i // i ≠ j} k →ₐ[k] R :=
  MvPolynomial.aeval fun i => g i * ↑(hj.unit⁻¹)

/-- `Spec R → 𝔸^N_k`, `uᵢ = gᵢ / gⱼ`, is formally unramified. -/
def ChartUnramified (g : ι → R) (j : ι) (hj : IsUnit (g j)) : Prop :=
  (chartMap k g j hj).toRingHom.FormallyUnramified

/-- The hyperplane section element `∑ ℓᵢ gᵢ` of `R`. -/
def hyperplaneElement [Fintype ι] (g : ι → R) (ℓ : ι → k) : R :=
  ∑ i, algebraMap k R (ℓ i) * g i

end KLOS

open CategoryTheory AlgebraicGeometry in
/-- The global section `∑ ℓᵢ sᵢ` of `L` cutting out the hyperplane section `ν⁻¹(V(ℓ))`. -/
def KLOS.hyperplaneSection {k : Type u} [Field k] {N : ℕ} {Z : Scheme.{u}} {L : Z.Modules}
    (f : Z ⟶ Spec (.of k)) (s : Fin (N + 1) → Γ(L, ⊤)) (ℓ : Fin (N + 1) → k) : Γ(L, ⊤) :=
  ∑ i, ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) (ℓ i) • s i

end
