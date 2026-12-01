module

public import LeanEval.Ore.Sporadic.J4C.GamEq
public import LeanEval.Ore.Sporadic.CertKitBig.ClassSum

public section

namespace CFSG.LeanEval.Ore.J4C

open CFSG.Sporadic.J4 Equiv

/-- From a class cover of `Gp` by `τ k` whose preimages are commutators in `J`, every element of
`C(cE)` is a commutator in `J`. -/
theorem lift_cover {K : ℕ} (τ : Fin K → Perm (Fin 1980)) (hτG : ∀ k, τ k ∈ Gp)
    (hcov : ∀ x : Gp, x = 1 ∨ ∃ k, IsConj (⟨τ k, hτG k⟩ : Gp) x)
    (hJ : ∀ k, ∃ γ : Gam, rho γ = τ k ∧ (γ : J) ∈ commutatorSet J) :
    ∀ g ∈ Subgroup.centralizer ({CFSG.Quasithin.J4M2.cE} : Set J), g ∈ commutatorSet J := by
  intro g hg
  have hgG : g ∈ Gam := by rw [Gam_eq_cent]; exact hg
  let γg : Gam := ⟨g, hgG⟩
  rcases hcov ⟨rho γg, MonoidHom.mem_range.2 ⟨γg, rfl⟩⟩ with h1 | ⟨k, hk⟩
  · have h2 : rho γg = 1 := congrArg Subtype.val h1
    have h3 : γg = 1 := rho_injective (by rw [h2, map_one])
    have : g = 1 := congrArg Subtype.val h3
    subst this
    exact ⟨1, 1, by simp⟩
  · obtain ⟨c, hc⟩ := isConj_iff.1 hk
    obtain ⟨δ, hδ⟩ := MonoidHom.mem_range.1 c.2
    obtain ⟨γk, hγk, hcomm⟩ := hJ k
    have hx : rho (δ * γk * δ⁻¹) = rho γg := by
      rw [map_mul, map_mul, map_inv, hδ, hγk]
      exact congrArg Subtype.val hc
    have hE : δ * γk * δ⁻¹ = γg := rho_injective hx
    have hJc : IsConj (γk : J) g := by
      refine isConj_iff.2 ⟨(δ : J), ?_⟩
      have := congrArg Subtype.val hE
      simpa using this
    exact mem_commutatorSet_of_isConj hJc hcomm

end CFSG.LeanEval.Ore.J4C
