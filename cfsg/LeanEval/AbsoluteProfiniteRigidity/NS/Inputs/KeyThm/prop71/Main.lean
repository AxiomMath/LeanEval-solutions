module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.prop71.Final2

/-! # `prop71` in terms of the hypotheses of the soluble case -/

public section

namespace NikolovSegal.KeyThm.Prop71

universe u

variable {G : Type u} [Group G]

theorem prop71_main [Finite G] {m : ℕ} (N Z : Subgroup G) (hN : IsQMN N) (hZ : IsZOf N Z)
    (hZc : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥) (hN' : ⁅N, N⁆ ≠ ⊥) (hN'Z : ⁅N, N⁆ ≤ Z)
    (x : Fin 3 → Fin m → G) (hx : ∀ i, Subgroup.closure (Set.range (x i)) ⊔ ⁅N, N⁆ = ⊤)
    (κ : G) (hκ : κ ∈ ⁅N, N⁆) :
    ∃ a : Fin 3 → Fin m → N,
      κ = prodFin fun i => prodFin fun j => pcomm (a i j : G) (x i j) := by
  have hcen : Z ≤ Subgroup.center G := by
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro g
    have h1 := Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
    rw [hZc, Subgroup.mem_bot, commutatorElement_def] at h1
    calc g * z = (z * g * z⁻¹ * g⁻¹) * (g * z) := by rw [h1, one_mul]
      _ = z * g := by group
  haveI : SolCtx N Z :=
    { normal_left := hN.1
      normal_right := hZ.1
      lt := hZ.2.1
      comm_le := hN'Z
      center_le := hcen
      max := fun Y hY hlt => hZ.2.2 Y hY hlt
      ne_bot := hN' }
  obtain ⟨p, hp, hpM, ⟨K⟩⟩ := exists_kline_group N Z
  by_cases h2 : p = 2
  · subst h2
    exact prop71_even N Z hN.2.1 K hpM x hx κ hκ
  · exact prop71_odd N Z hp h2 K x hx κ hκ

end NikolovSegal.KeyThm.Prop71
