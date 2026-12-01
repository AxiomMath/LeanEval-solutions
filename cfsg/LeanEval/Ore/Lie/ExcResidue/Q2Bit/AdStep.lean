module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.AdGen

/-!
# One Levi root step on a radical root operator, any type, characteristic 2

`Ad(x_γ(s)) E_α = E_α + Σ_{q=1 factors} c s^p E_{pγ+α}` where the factors come from the pair-table
row of `(γ, α)` (`commRow`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LeanEval.Ore.ExcSmall.Fpf
open scoped commutatorElement

variable {τ : Tag} {K : Type} [Field K]

/-- factor list `(β, coefficient, q)` for `⁅x_γ(s), x_α(1)⁆`. -/
@[expose] def adFac (τ : Tag) (K : Type) [Field K] (γ α : Fin τ.rank → ℤ) (s : K) :
    List ((Fin τ.rank → ℤ) × K × ℕ) :=
  (commRow τ γ α).map fun f => (f.1 • γ + f.2.1 • α, (f.2.2.2 : K) * s ^ f.1, f.2.1)

theorem ad_step [CharP K 2] (ρ : (Fin τ.rank → ℤ) → ℤ)
    (hρ : ∀ u v : Fin τ.rank → ℤ, ρ (u + v) = ρ u + ρ v)
    {γ α : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (hα : IsRoot τ α) (hγ0 : ρ γ = 0) (hα1 : 1 ≤ ρ α)
    (s : K) :
    (pinnedX τ K γ s : Module.End K (RootModule τ K)) * pinnedE τ K α *
        (((pinnedX τ K γ s)⁻¹ : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) =
      pinnedE τ K α + facLead τ K (adFac τ K γ α s) := by
  have hne : γ ≠ α := fun h => by rw [h] at hγ0; omega
  have h0 : ρ (0 : Fin τ.rank → ℤ) = 0 := by
    have := hρ 0 0
    simp only [add_zero] at this
    omega
  have hne' : γ ≠ -α := fun h => by
    have h2 := hρ α (-α)
    rw [add_neg_cancel, h0] at h2
    rw [h] at hγ0
    omega
  obtain ⟨hspec, hform⟩ := comm_by_label hγ hα hne hne'
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hform' := hform K h2 s 1
  have hnsmul : ∀ (n : ℕ) (v : Fin τ.rank → ℤ), ρ (n • v) = n * ρ v := fun n v => rho_nsmul ρ hρ n v
  refine ad_list ρ hρ hγ hα hγ0 hα1 s (adFac τ K γ α s) ?_ ?_
  · intro f hf
    obtain ⟨f0, hf0, rfl⟩ := List.mem_map.1 hf
    obtain ⟨hr, hp, hq⟩ := hspec f0 hf0
    refine ⟨hr, hq, ?_⟩
    simp only [hρ, hnsmul, hγ0, mul_zero, zero_add]
  · set Z := ((commRow τ γ α).map fun f => pinnedX τ K (f.1 • γ + f.2.1 • α)
      ((f.2.2.2 : K) * s ^ f.1 * 1 ^ f.2.1)).prod with hZdef
    have hZ : facProd τ K (adFac τ K γ α s) = (Z : Module.End K (RootModule τ K)) := by
      have := map_list_prod (Units.coeHom (Module.End K (RootModule τ K)))
        ((commRow τ γ α).map fun f => pinnedX τ K (f.1 • γ + f.2.1 • α)
          ((f.2.2.2 : K) * s ^ f.1 * 1 ^ f.2.1))
      simp only [Units.coeHom_apply] at this
      rw [hZdef, this]
      simp [facProd, adFac, List.map_map, Function.comp_def]
    have hc : (pinnedX τ K γ s) * (pinnedX τ K α 1) * (pinnedX τ K γ s)⁻¹ = Z * pinnedX τ K α 1 := by
      rw [commutatorElement_def] at hform'
      rw [← hform']; group
    rw [hZ]
    have := congrArg (fun u : (Module.End K (RootModule τ K))ˣ => (u : Module.End K (RootModule τ K))) hc
    simpa only [Units.val_mul] using this

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
