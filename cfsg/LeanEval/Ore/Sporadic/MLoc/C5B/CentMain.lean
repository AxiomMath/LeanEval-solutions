module

public import LeanEval.Ore.Sporadic.MLoc.C5B.CentInst
public import LeanEval.Ore.Sporadic.MLoc.C5B.CentInst2

/-!
# `|C_{⟨z⟩ J̃}(v')| ≥ 19200` from two commutation identities
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData Inst

/-- If `a, b` act on `Q/Z` by `MA, MB`, and the words `W1`, `W2` commute with `v`, then `|C_G(v)| ≥ 3840·5`. -/
theorem lb_cent_vp {G : Type*} [Group G] [Finite G] (D : HeisData G)
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b v : G) (ha : Act D a MA) (hb : Act D b MB)
    (hv1 : wordElt a b W1 * v = v * wordElt a b W1) (hv2 : wordElt a b W2 * v = v * wordElt a b W2) :
    19200 ≤ Nat.card (Subgroup.centralizer ({v} : Set G)) := by
  have := lb_centralizer_words D hω a b v MA MAi MB MBi ha hb MAi_ok MBi_ok W1 W2 hv1 hv2 centChain
    cent_chain_ok
  rwa [cent_chain_prod] at this


/-- any subgroup `K` containing `z` and the two words `W1`, `W2` has `19200 ≤ |K|`
(take `K = C(z) ∩ C(w) ∩ C(x)` and check the words commute with `w` and `x`). -/
theorem lb_K_vp {G : Type*} [Group G] [Finite G] (D : HeisData G)
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b : G) (ha : Act D a MA) (hb : Act D b MB) (K : Subgroup G)
    (h1 : wordElt a b W1 ∈ K) (h2 : wordElt a b W2 ∈ K) (hz : D.z ∈ K) :
    19200 ≤ Nat.card K := by
  have := lb_subgroup_words D hω a b MA MAi MB MBi ha hb MAi_ok MBi_ok W1 W2 K h1 h2 hz centChain
    cent_chain_ok
  rwa [cent_chain_prod] at this

/-- any subgroup `K` containing `z` and the two words `W1V2`, `W2V2` has `19200 ≤ |K|`
(take `K = C(z) ∩ C(w) ∩ C(x)` and check the words commute with `w` and `x`). -/
theorem lb_K_v2 {G : Type*} [Group G] [Finite G] (D : HeisData G)
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b : G) (ha : Act D a MA) (hb : Act D b MB) (K : Subgroup G)
    (h1 : wordElt a b W1V2 ∈ K) (h2 : wordElt a b W2V2 ∈ K) (hz : D.z ∈ K) :
    19200 ≤ Nat.card K := by
  have := lb_subgroup_words D hω a b MA MAi MB MBi ha hb MAi_ok MBi_ok W1V2 W2V2 K h1 h2 hz centChainV2
    cent_chain_okV2
  rwa [cent_chain_prodV2] at this

/-- any subgroup `K` containing `z` and the two words `W1V12`, `W2V12` has `19200 ≤ |K|`
(take `K = C(z) ∩ C(w) ∩ C(x)` and check the words commute with `w` and `x`). -/
theorem lb_K_v12 {G : Type*} [Group G] [Finite G] (D : HeisData G)
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (a b : G) (ha : Act D a MA) (hb : Act D b MB) (K : Subgroup G)
    (h1 : wordElt a b W1V12 ∈ K) (h2 : wordElt a b W2V12 ∈ K) (hz : D.z ∈ K) :
    19200 ≤ Nat.card K := by
  have := lb_subgroup_words D hω a b MA MAi MB MBi ha hb MAi_ok MBi_ok W1V12 W2V12 K h1 h2 hz centChainV12
    cent_chain_okV12
  rwa [cent_chain_prodV12] at this

end CFSG.LeanEval.Ore.M.C5B
