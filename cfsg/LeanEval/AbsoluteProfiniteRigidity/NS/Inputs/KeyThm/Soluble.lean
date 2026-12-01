module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.QMN
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.zerochange.Assembly
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Main

/-! # The soluble case: NS 2007 I Proposition 7.1 and the zero-change lift — nodes `kt-prop71`,
`kt-zerochange` -/

public section

namespace NikolovSegal.KeyThm

universe u

variable {G : Type u} [Group G]

/-- **NS 2007 I, Proposition 7.1** (existence form): in the soluble non-abelian case
(`[Z,G] = 1`, `1 ≠ N' ≤ Z`) every `κ ∈ N'` is `∏_{i<3} ∏ⱼ [a i j, x i j]` with `a i j ∈ N`,
for any three tuples `x i` generating `G` modulo `N'`. -/
theorem prop71 [Finite G] {d m : ℕ} (g : Fin d → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (hm : d + 2 ≤ m) (N Z : Subgroup G) (hN : IsQMN N) (hZ : IsZOf N Z)
    (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN' : ⁅N, N⁆ ≠ ⊥) (hN'Z : ⁅N, N⁆ ≤ Z)
    (x : Fin 3 → Fin m → G) (hx : ∀ i, Subgroup.closure (Set.range (x i)) ⊔ ⁅N, N⁆ = ⊤)
    (κ : G) (hκ : κ ∈ ⁅N, N⁆) :
    ∃ a : Fin 3 → Fin m → N, κ = prodFin fun i => prodFin fun j => pcomm (a i j : G) (x i j) :=
  Prop71.prop71_main N Z hN hZ hZc hN' hN'Z x hx κ hκ

/-- **Zero-change lift** (via Warning's theorem): in the same setting, right-multiplying the `z`'s
by suitable elements of `N` restores generation without changing the value of the main tuple. -/
theorem exists_zeroChange_lift (d : ℕ) : ∃ c : ℕ, ∀ (L : ℕ), c ≤ L →
    ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G), Subgroup.closure (Set.range g) = ⊤ →
    ∀ (N Z : Subgroup G), IsQMN N → IsZOf N Z → ⁅Z, (⊤ : Subgroup G)⁆ = ⊥ → ⁅N, N⁆ ≠ ⊥ →
    ⁅N, N⁆ ≤ Z → ∀ (u z : Fin L → G),
    Subgroup.closure (Set.range (dirElt u z)) ⊔ N = ⊤ →
    ∃ b : Fin L → N, mainProd u (fun j => z j * b j) = mainProd u z ∧
      Subgroup.closure (Set.range (dirElt u fun j => z j * b j)) = ⊤ := by
  exact zeroChange_aux d

end NikolovSegal.KeyThm
