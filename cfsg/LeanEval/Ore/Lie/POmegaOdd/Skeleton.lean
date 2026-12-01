module

public import LeanEval.Ore.Lie.POmegaOdd.Act
public import LeanEval.Ore.Lie.POmegaOdd.Zero
public import LeanEval.Ore.Lie.POmegaOdd.Levi
public import LeanEval.Ore.Lie.POmegaOdd.SpinKer
public import LeanEval.Ore.Lie.POmegaOdd.Pivot

/-!
# Levi recursion for the Gauss step: statements (some open)

`e₁ = Pi.single (inl 0) 1`, `f₁ = Pi.single (inr (inl 0)) 1` in the model of `Ω_{2n+3}`.
`embGL : GL (Ix n) → GL (Ix (n+1))` is the block embedding fixing `e₁, f₁`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

/-- **Levi step** (linear algebra): a pivot `B(g e₁, f₁) = 1` gives `g = z⁻ · emb(g') · z⁺`. -/
theorem levi_step (n : ℕ) {g : GL (Ix (n + 1)) K} (hg : g ∈ IsoGrp (StatedQuadOdd (n + 1) K))
    (hp : Bf (act g (e1 n)) (f1 n) = 1) :
    ∃ a ∈ Zlow n K, ∃ z ∈ Zup n K, ∃ g' ∈ IsoGrp (StatedQuadOdd n K),
      g = a * embGL n g' * z := levi_step' n hg hp

/-- **Pivot existence** (open): every `g ∈ SpinKer_{n+1}` (in particular every `g ∈ Ω_{2n+3}(K)`) is
`O`-conjugate to an element with `B(g e₁, f₁) = 1`. (Rank one, `n = 0`, is where the spinor norm
genuinely enters: `SO₃ ∖ Ω₃` fails.) -/
theorem exists_pivot (n : ℕ) [Finite K] (h2 : (2 : K) ≠ 0) (hq : 4 * n + 7 ≤ Nat.card K)
    {g : GL (Ix (n + 1)) K} (hg : g ∈ spinKer h2 (n + 1)) :
    ∃ k ∈ IsoGrp (StatedQuadOdd (n + 1) K), Bf (act (k * g * k⁻¹) (e1 n)) (f1 n) = 1 :=
  exists_pivot_spinKer n h2 hg

/-- Rank `0`: `Ω_1 = 1`. -/
theorem omega_zero (K : Type) [Field K] {g : GL (Ix 0) K} (hg : g ∈ StatedOmega (StatedQuadOdd 0 K)) :
    g = 1 := omega_zero' K hg

end CFSG.LeanEval.Ore
