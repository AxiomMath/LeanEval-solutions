module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.HO

/-!
# C5B-J: transport of `hO` from `G = C(z)` to the ambient group
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

/-- `hO` for `C(z) ⊓ C(w)` inside an ambient group `X`, from `hO` inside `G = C(z)` -/
theorem hO_ambient {X : Type*} [Group X] (z w : X) (hwz : w ∈ Subgroup.centralizer ({z} : Set X))
    (hG : ∀ K' : Subgroup (Subgroup.centralizer ({z} : Set X)),
      K' ≤ Subgroup.centralizer ({(⟨w, hwz⟩ : Subgroup.centralizer ({z} : Set X))} :
        Set (Subgroup.centralizer ({z} : Set X))) →
      (∀ c ∈ Subgroup.centralizer ({(⟨w, hwz⟩ : Subgroup.centralizer ({z} : Set X))} :
        Set (Subgroup.centralizer ({z} : Set X))), ∀ k ∈ K', c * k * c⁻¹ ∈ K') →
      Odd (Nat.card K') → ∀ k ∈ K', ∀ g : Subgroup.centralizer ({z} : Set X), k * g = g * k) :
    ∀ K : Subgroup X,
      K ≤ Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X) →
      (∀ c ∈ Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X),
        ∀ k ∈ K, c * k * c⁻¹ ∈ K) →
      Odd (Nat.card K) → ∀ k ∈ K, ∀ g ∈ Subgroup.centralizer ({z} : Set X), k * g = g * k := by
  intro K hKle hKn hodd k hk g hg
  set S := Subgroup.centralizer ({z} : Set X) with hS
  let K' : Subgroup S := K.subgroupOf S
  have hKS : K ≤ S := fun x hx => (hKle hx).1
  have h1 : K' ≤ Subgroup.centralizer ({(⟨w, hwz⟩ : S)} : Set S) := by
    intro k' hk'
    rw [Subgroup.mem_subgroupOf] at hk'
    refine Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext ?_)
    exact Subgroup.mem_centralizer_singleton_iff.1 (hKle hk').2
  have h2 : ∀ c ∈ Subgroup.centralizer ({(⟨w, hwz⟩ : S)} : Set S), ∀ k ∈ K', c * k * c⁻¹ ∈ K' := by
    intro c hc k' hk'
    rw [Subgroup.mem_subgroupOf] at hk' ⊢
    have hcw : (c : X) ∈ Subgroup.centralizer ({w} : Set X) :=
      Subgroup.mem_centralizer_singleton_iff.2 (congrArg Subtype.val
        (Subgroup.mem_centralizer_singleton_iff.1 hc))
    simpa using hKn c ⟨c.2, hcw⟩ k' hk'
  have h3 : Odd (Nat.card K') := by
    have : Nat.card K' = Nat.card K := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKS).toEquiv
    rw [this]; exact hodd
  have := hG K' h1 h2 h3 ⟨k, hKS hk⟩ ((Subgroup.mem_subgroupOf).2 hk) ⟨g, hg⟩
  exact congrArg Subtype.val this

end CFSG.LeanEval.Ore.M.C5B
