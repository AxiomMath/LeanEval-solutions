module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeOmega6

/-!
# ²E₆(3), node 1: `ω` swaps the radicals; `node1_omega`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.LieType.CurtisTits CFSG.ClassicalInvolution.ModelFacts CFSG.LeanEval.Ore.TrialityD4Core
  CFSG.LieType.RootSystem
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem wP_rev_level : ∀ β, IsRoot .F4 β →
    (actW wPword.reverse β) ⟨1, by decide⟩ = - β ⟨1, by decide⟩ := by
  rw [forall_f4]; decide +kernel

theorem wt_rev (β : Fin (Tag.rank .F4) → ℤ) (hβ : IsRoot .F4 β) :
    (-wtN (nf 1) : (Fin (Tag.rank .F4) → ℤ) →+ ℤ) (actW wPword.reverse β) = wtN (nf 1) β := by
  rw [AddMonoidHom.neg_apply]
  have := wP_rev_level β hβ
  change -(actW wPword.reverse β ⟨1, by decide⟩) = β ⟨1, by decide⟩
  rw [this, neg_neg]

include hθ in
theorem omega_rad {z : fixedGroup k θ} (hz : z ∈ RadN k θ (nf 1) 1) :
    (omegaG θ)⁻¹ * z * omegaG θ ∈ NegRadN k θ (nf 1) 1 := by
  have key : RadN k θ (nf 1) 1 ≤ (NegRadN k θ (nf 1) 1).comap (MulAut.conj (omegaG θ)⁻¹).toMonoidHom := by
    refine iSup₂_le fun β hβ x hx => ?_
    obtain ⟨hβr, hm⟩ := hβ
    have hr : IsRoot .F4 β := (mem_roots_iff k θ).1 hβr
    have hmem := Nw_inv_conj_mem hθ wPword hr hx
    have hr' : IsRoot .F4 (actW wPword.reverse β) := isRoot_actW _ hr
    rw [Subgroup.mem_comap]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    refine Layer.mem_Fil _ _ _ (β := actW wPword.reverse β) ((mem_roots_iff k θ).2 hr') ?_ hmem
    exact le_of_le_of_eq hm (wt_rev β hr).symm
  have := key hz
  simpa using this

include hθ in
/-- **`ω`.** The Weyl element `n_{w^P}` satisfies `Node1Omega` (no hypothesis on the field size needed). -/
theorem node1_omega_exists : ∃ ω : fixedGroup k θ, Node1Omega hθ ω :=
  ⟨omegaG θ, { rho_fix := fun M => omega_rho_fix hθ M
               psi_act := fun g => omega_psi_act hθ g
               rad := fun z hz => omega_rad hθ hz }⟩

/-- the stub's signature -/
theorem node1_omega (_hk : Nat.card k = 3 ^ 2) (_hFr : ∀ c, θ c = c ^ 3) :
    ∃ ω : fixedGroup k θ, Node1Omega hθ ω := node1_omega_exists hθ

end CFSG.LeanEval.Ore.TwistedE6Core
