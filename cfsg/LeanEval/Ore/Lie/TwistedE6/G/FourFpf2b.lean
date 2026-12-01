module

public import LeanEval.Ore.Lie.TwistedE6.G.FourFpf2
public import LeanEval.Ore.Lie.TwistedE6.G.FourOmega1

/-!
# ²E₆(4), node 0: `su6Hom f` centralises the layer-2 group
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Universal
  CFSG.LeanEval.Ore.TwistedE6G CFSG.LeanEval.Ore.TrialityD4Core
open scoped MatrixGroups

variable {k : Type} [Field k]

theorem level2_orth : ∀ α ∈ rootFinset Tag.E6, (α (nd 1) = 2 ∨ α (nd 1) = -2) →
    ∀ i : Fin 5, ∀ ε : Bool, α + sgnRoot (su6Node i) ε ≠ 0 ∧
      (α + sgnRoot (su6Node i) ε) ∉ rootFinset Tag.E6 := by
  unfold sgnRoot su6Node
  decide +kernel

theorem commute_level2_simple {α : Fin (Tag.rank .E6) → ℤ} (hα : IsRoot .E6 α)
    (hl : α (nd 1) = 2 ∨ α (nd 1) = -2) (i : Fin 5) (ε : Bool) (c d : k) :
    Commute (e6Data_valid.xm k α c) (e6Data_valid.xm k (sgnRoot (su6Node i) ε) d) := by
  obtain ⟨hne, hnr⟩ := level2_orth α (mem_rootFinset.2 hα) hl i ε
  have hβ : IsRoot .E6 (sgnRoot (su6Node i) ε) := by
    cases ε
    · exact isRoot_neg_single _ _
    · exact isRoot_single _ _
  have := (e6Data_valid.commutator_xm k hα hβ hne).2 (fun h => hnr (mem_rootFinset.2 h)) c d
  exact commutatorElement_eq_one_iff_commute.1 this

theorem commute_level2_up {α : Fin (Tag.rank .E6) → ℤ} (hα : IsRoot .E6 α)
    (hl : α (nd 1) = 2 ∨ α (nd 1) = -2) (i : Fin 5) (c d : k) :
    Commute (e6Data_valid.xm k α c) (e6Data_valid.xm k (Pi.single (su6Node i) 1) d) := by
  have := commute_level2_simple hα hl i true c d
  simpa [sgnRoot] using this

theorem commute_level2_down {α : Fin (Tag.rank .E6) → ℤ} (hα : IsRoot .E6 α)
    (hl : α (nd 1) = 2 ∨ α (nd 1) = -2) (i : Fin 5) (c d : k) :
    Commute (e6Data_valid.xm k α c) (e6Data_valid.xm k (-Pi.single (su6Node i) 1) d) := by
  have := commute_level2_simple hα hl i false c d
  simpa [sgnRoot] using this

theorem su6phi_comm_level2 {α : Fin (Tag.rank .E6) → ℤ} (hα : IsRoot .E6 α)
    (hl : α (nd 1) = 2 ∨ α (nd 1) = -2) (c : k) (g : SL(6, k)) :
    su6phi k g * e6Data_valid.xm k α c = e6Data_valid.xm k α c * su6phi k g := by
  have hle : (Subgroup.centralizer ({e6Data_valid.xm k α c} : Set (e6Data_valid.minGroup k))).comap
      (su6phi k) = ⊤ := by
    refine eq_top_of_simple _ fun i d => ⟨?_, ?_⟩
    · rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz, su6phi_upper]
      exact (commute_level2_up hα hl i c d).eq
    · rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz, su6phi_lower]
      exact (commute_level2_down hα hl i c d).eq
  have := Subgroup.mem_comap.1 (hle ▸ Subgroup.mem_top g)
  rw [Subgroup.mem_centralizer_iff] at this
  exact (this _ rfl).symm

end CFSG.LeanEval.Ore.TwistedE6Core
