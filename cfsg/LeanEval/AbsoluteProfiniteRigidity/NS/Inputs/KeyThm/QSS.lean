module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.Core
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.Components

/-! # Twisted commutators in a quasi-semisimple chief section (NS 2007 I, Prop. 11.1) — node
`kt-qss` -/

public section

namespace NikolovSegal.KeyThm

universe u

/-- **NS 2007 I, Proposition 11.1** in the Key-Theorem setting: `N/Z` a non-abelian minimal normal
subgroup of `G/Z`, `Z` central, `N` perfect.  Then for any `γ δ : Fin D → G`, every element of `N`
is `∏ᵢ aᵢ⁻¹ bᵢ⁻¹ aᵢ^{γᵢ} bᵢ^{δᵢ}` with `aᵢ, bᵢ ∈ N`.  (Lift to the direct product of the
quasisimple components; reduce to one component as in NS07 §11; apply `TwistedCoverQS`.) -/
theorem qssTwisted (hTC : TwistedCoverQS.{u}) : ∃ D : ℕ,
    ∀ (G : Type u) [Group G] [Finite G] (N Z : Subgroup G), N.Normal → Z.Normal → Z < N →
    Z ≤ Subgroup.center G → ⁅N, N⁆ = N →
    (∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N) →
    ∀ (γ δ : Fin D → G) (κ : G), κ ∈ N → ∃ a b : Fin D → N,
      κ = prodFin fun i => ((a i : G))⁻¹ * ((b i : G))⁻¹ * pconj (a i : G) (γ i) *
        pconj (b i : G) (δ i) := by
  obtain ⟨D, hD⟩ := hTC
  refine ⟨D, fun G _ _ N Z hN hZ hZN hZc hperf hmin γ δ κ hκ => ?_⟩
  haveI := hN
  haveI := hZ
  obtain ⟨S, _, _, I, _, _, π, hSq, hπN, hπsurj, hconj⟩ :=
    QSS.components_data N Z hZN hZc hperf hmin
  choose σ a hσ using fun g : G => hconj g
  obtain ⟨κ', hκ'⟩ := hπsurj κ hκ
  obtain ⟨x, y, hxy⟩ := QSS.core_twisted (D := D) (hD S hSq) (fun i => σ (γ i)) (fun i => σ (δ i))
    (fun i => a (γ i)) (fun i => a (δ i)) κ'
  refine ⟨fun i => ⟨π (x i), hπN _⟩, fun i => ⟨π (y i), hπN _⟩, ?_⟩
  have key : κ' = prodFin fun i => (x i)⁻¹ * (y i)⁻¹ * (fun s => a (γ i) s (x i (σ (γ i) s))) *
      (fun s => a (δ i) s (y i (σ (δ i) s))) := by
    funext s
    rw [hxy s]
    simp [prodFin, QSS.TSys, Pi.list_prod_apply, List.map_ofFn, Function.comp_def]
  rw [← hκ', key]
  simp only [prodFin, map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_inv]
  congr 2
  funext i
  simp only [pconj, ← hσ]

end NikolovSegal.KeyThm
