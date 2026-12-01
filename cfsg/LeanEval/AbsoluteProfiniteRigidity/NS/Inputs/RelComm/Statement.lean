module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs

/-! # Input C: the two halves of NS 2012, Theorem `rel` (i) (sub-lead `relcomm`)

NS12 prove `ThmC` (our `RelCommBound`) from
* **GENS** (NS12 Theorem `gens`): if `K ⊴ G`, `K ≤ G₀` and `G = G'⟨Y⟩ = K⟨Y⟩` (`|Y| = r`,
  `d(G) ≤ d`), then boundedly many `K`-conjugates `y_i^{x_ij}` generate `G`;
* **ABS** (NS12 Theorem `rel`(i) applied to a *generating* tuple, i.e. Theorem `abs` for
  `H ≤ G₀`): if `g₁,…,g_m` generate `G` and `H ⊴ G`, `H ≤ G₀`, then
  `[H,G] = (∏ᵢ [H,gᵢ][H,gᵢ⁻¹])^{*f(m)}`.
Commutator convention as in `RelCommBound`: `[h,y] = h⁻¹ y⁻¹ h y`; conjugate `y^x = x⁻¹ y x`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- **GENS** (NS12 Theorem `gens`). -/
def GensBound : Prop :=
  ∀ r d : ℕ, ∃ k : ℕ, ∀ (G : Type u) [Group G] [Finite G] (s : Finset G), s.card ≤ d →
    Subgroup.closure (s : Set G) = ⊤ →
    ∀ K : Subgroup G, K.Normal → K ≤ finG0 G →
    ∀ y : Fin r → G, K ⊔ Subgroup.closure (Set.range y) = ⊤ →
      commutator G ⊔ Subgroup.closure (Set.range y) = ⊤ →
      ∃ x : Fin r → Fin k → K,
        Subgroup.closure (Set.range fun p : Fin r × Fin k =>
          ((x p.1 p.2 : G))⁻¹ * y p.1 * (x p.1 p.2 : G)) = ⊤

/-- **ABS** for `H ≤ G₀` (NS12 Theorem `abs`/`rel`(i) with a generating tuple). -/
def AbsBound : Prop :=
  ∀ m : ℕ, ∃ f : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin m → G),
    Subgroup.closure (Set.range g) = ⊤ →
    ∀ H : Subgroup G, H.Normal → H ≤ finG0 G →
    ∀ x ∈ ⁅H, (⊤ : Subgroup G)⁆, ∃ a b : Fin f → Fin m → H,
      x = prodFin fun k => prodFin fun i =>
        ((a k i : G))⁻¹ * (g i)⁻¹ * (a k i : G) * g i *
          (((b k i : G))⁻¹ * g i * (b k i : G) * (g i)⁻¹)

end NikolovSegal.RelComm
