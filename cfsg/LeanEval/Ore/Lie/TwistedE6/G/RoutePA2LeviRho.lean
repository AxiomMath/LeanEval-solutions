module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2LeviDecomp
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLevi
public import LeanEval.Ore.Lie.TwistedE6.G.FieldsA3

/-!
# Route P, ²E₆ Levi: the A₁(q) factor is `rho hθ j3 (SL₂)`

`j3` is the `GaussCore` index of the relative node 0 (the fixed `E₆` node 1).  Its root groups are
`xx`/`yy` images; `rho hθ j3` commutes with `ψ(SL₃)` and lies in `LeviP`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg CFSG.LieType.Chevalley CFSG.ClassicalInvolution.ModelFacts Matrix
open scoped MatrixGroups commutatorElement

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem exists_xx : ∀ x ∈ twistedRootGroup k θ (Pi.single (nf 0) 1),
    ∃ a : Apar θ j3, x = xx hθ j3 a := by
  intro u hu
  have h1 : TwistedE6.rho (Pi.single (nd 1) 1) = Pi.single (nd 1) 1 := by
    rw [TwistedE6.rho_single]; congr 2
  have hp : proj (Pi.single (nd 1) 1 : Fin (Tag.rank .E6) → ℤ) = Pi.single (nf 0) 1 := by
    rw [proj_single]; rfl
  rw [← hp] at hu
  obtain ⟨c, hc, huc⟩ := (mem_twistedRootGroup_iff_of_fixed θ (isRoot_single _ _) rfl h1 u).1 hu
  refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
  change (u : e6Data_valid.minGroup k) = (slFixedHom θ (a := nd 1) (by decide) (uSL (⟨c, hc⟩ : fixedFieldE6 θ)) :
    e6Data_valid.minGroup k)
  rw [huc, slFixedHom_val, A.map_uSL, slE_upper]

theorem exists_yy : ∀ x ∈ twistedRootGroup k θ (-Pi.single (nf 0) 1),
    ∃ a : Apar θ j3, x = yy hθ j3 a := by
  intro u hu
  have h1 : TwistedE6.rho (-Pi.single (nd 1) 1) = -Pi.single (nd 1) 1 := by
    rw [TwistedE6.rho_neg_single]; congr 2
  have hp : proj (-Pi.single (nd 1) 1 : Fin (Tag.rank .E6) → ℤ) = -Pi.single (nf 0) 1 := by
    rw [map_neg, proj_single]; rfl
  rw [← hp] at hu
  obtain ⟨c, hc, huc⟩ := (mem_twistedRootGroup_iff_of_fixed θ (isRoot_neg_single _ _) rfl h1 u).1 hu
  refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
  change (u : e6Data_valid.minGroup k) = (slFixedHom θ (a := nd 1) (by decide) (vSL (⟨c, hc⟩ : fixedFieldE6 θ)) :
    e6Data_valid.minGroup k)
  rw [huc, slFixedHom_val, A.map_vSL, slE_lower]

theorem xx_j3_mem (a : Apar θ j3) : xx hθ j3 a ∈ twistedRootGroup k θ (Pi.single (nf 0) 1) :=
  A.xx_mem_root hθ j3 a

theorem yy_j3_mem (a : Apar θ j3) : yy hθ j3 a ∈ twistedRootGroup k θ (-Pi.single (nf 0) 1) :=
  A.yy_mem_root hθ j3 a

theorem commute_rho_psi (M : SL(2, Apar θ j3)) (g : SL(3, k)) :
    Commute (rho hθ j3 M) (psiLevi θ hθ g) := by
  have hle : (Subgroup.centralizer {psiLevi θ hθ g}).comap (rho hθ j3) = ⊤ := by
    rw [eq_top_iff, ← A.sl2_closure_uv (Apar θ j3), Subgroup.closure_le]
    rintro h (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have := commute_psi_A1 hθ (s := 1) (Or.inl rfl) (x := xx hθ j3 a)
        (by rw [one_smul]; exact xx_j3_mem hθ a) g
      exact this.symm.eq
    · rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have := commute_psi_A1 hθ (s := -1) (Or.inr rfl) (x := yy hθ j3 a)
        (by rw [neg_one_smul]; exact yy_j3_mem hθ a) g
      exact this.symm.eq
  have h2 : M ∈ (Subgroup.centralizer {psiLevi θ hθ g}).comap (rho hθ j3) := by rw [hle]; trivial
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff] at h2
  exact (h2 _ rfl).symm

theorem rho_mem_LeviP (M : SL(2, Apar θ j3)) : rho hθ j3 M ∈ LeviP k θ hθ := by
  have hle : (LeviP k θ hθ).comap (rho hθ j3) = ⊤ := by
    rw [eq_top_iff, ← A.sl2_closure_uv (Apar θ j3), Subgroup.closure_le]
    rintro h (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact root0_le_LeviP hθ (.basis _) (wt1_single_nf _ (by decide)) (xx_j3_mem hθ a)
    · exact root0_le_LeviP hθ (isRoot_neg_single _ _)
        (by rw [map_neg, wt1_single_nf _ (by decide), neg_zero]) (yy_j3_mem hθ a)
  have h2 : M ∈ (LeviP k θ hθ).comap (rho hθ j3) := by rw [hle]; trivial
  exact h2

end CFSG.LeanEval.Ore.TwistedE6Core
