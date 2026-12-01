module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.VanishingCycles.Specialization
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The conical local model at a bad point: set-up

Skeleton for the node `LOC` of `BLUEPRINT-SS21.md` (replaces Lemma 2.6 of Sawin–Shusterman).

Everything is over an algebraically closed field `k` and torsion coefficients `Λ = ZMod ℓ`
(`ℓ` odd, `ℓ ≠ char k`).  For a polynomial `G` in `n` variables we write `U_G = {G ≠ 0} ⊆ 𝔸ⁿ`
and `L_G` for the quadratic Kummer sheaf of `G` (the `(-1)`-eigensheaf of `y² = G`) on `U_G`.

The genuine groups are `Kummer.Hc k ℓ G hk i = H^i_c(U_G, L_G)` and
`Kummer.Hmil ℓ hk G m i = H^i(F_x, j_! L_G)` (Milnor fibre of the pencil `G ↦ x_last` at `x`, for a
choice `m : Kummer.MilnorChoice n x` of geometric points; independence of the choice is not needed
in the statements, which are quantified over all choices); see `ChowlaDraft/Etale/KummerSheaf.lean`.

* `rootsNorm α t` : `G_{g'}(h', c) = ∏_{α} (h'(α) + c α^t)` — the norm form of the model.
* `pencilNorm α f t` : `G_{f,g}(h, c) = ∏_{α} (f(α) + h(α) + c α^t)`.
* `fibrePoly G c₀` : the fibre `G(·, c₀)` of the pencil.
-/

@[expose] public section

universe u

namespace ChowlaDraft
namespace LocalModel

open MvPolynomial

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The linear form `h(α) + c α^t = ∑_{j<t} α^j x_j + α^t x_t` on `k^{t+1}`. -/
noncomputable def linForm (t : ℕ) (α : k) : MvPolynomial (Fin (t + 1)) k :=
  (∑ j : Fin t, C (α ^ (j : ℕ)) * X (Fin.castSucc j)) + C (α ^ t) * X (Fin.last t)

/-- The norm form of the model pencil for the modulus with root multiset `αs`:
`G_{g'}(h', c) = ∏_{α} (h'(α) + c α^t)`. -/
noncomputable def rootsNorm (αs : Multiset k) (t : ℕ) : MvPolynomial (Fin (t + 1)) k :=
  (αs.map (linForm t)).prod

/-- The norm form of the pencil `c ↦ U_{f + cT^t, t}`:
`G_{f,g}(h, c) = ∏_{α} (f(α) + h(α) + c α^t)`. -/
noncomputable def pencilNorm (αs : Multiset k) (f : Polynomial k) (t : ℕ) :
    MvPolynomial (Fin (t + 1)) k :=
  (αs.map fun α => C (f.eval α) + linForm t α).prod

/-- The fibre `G(·, c₀)` of a pencil `G ∈ k[x_0..x_{n-1}, c]` over `c = c₀`. -/
noncomputable def fibrePoly {n : ℕ} (G : MvPolynomial (Fin (n + 1)) k) (c₀ : k) :
    MvPolynomial (Fin n) k :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) k) (fun j => X j) (C c₀)) G

/-- The point `(h₀, 0)` of `𝔸^{t+1}` with `h₀(α) = ∑ h₀_j α^j`. -/
def badPoint {t : ℕ} (h₀ : Fin t → k) : Fin (t + 1) → k :=
  Fin.snoc (α := fun _ => k) h₀ 0

/-- The roots of `g' = gcd(f + h₀, g)`: the roots `α` of `g` with `f(α) + h₀(α) = 0`. -/
noncomputable def badRoots (αs : Multiset k) (f : Polynomial k) {t : ℕ} (h₀ : Fin t → k) :
    Multiset k := by
  classical
  exact αs.filter fun α => f.eval α + ∑ j : Fin t, h₀ j * α ^ (j : ℕ) = 0

end LocalModel
end ChowlaDraft
