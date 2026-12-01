module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwRoots
public import LeanEval.Ore.Lie.TrialityD4.Core

/-!
# ³D₄(q): twisted route P, the signed level filtration `FS s j k` and commutators of root groups
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.TitsSimplicity
  CFSG.LieType.Steinberg.TwistedD4 CFSG.LieType.RootSystem
open scoped commutatorElement

variable {K : Type} [Field K] (σ : K →+* K) (hσ : ∀ c, σ (σ (σ c)) = c)

/-- Roots of sign `s` (`±1`) and signed level `≥ k`. -/
@[expose] def FSet (s : ℤ) (j : Fin (Tag.rank .G2)) (k : ℕ) : Set (Fin (Tag.rank .G2) → ℤ) :=
  {β | IsRoot .G2 β ∧ 0 < s * ht β ∧ (k : ℤ) ≤ s * lvl j β}

@[expose] def FS (s : ℤ) (j : Fin (Tag.rank .G2)) (k : ℕ) : Subgroup (twistedGroup σ) :=
  ⨆ β ∈ FSet s j k, twistedRootGroup σ β

variable {σ}

theorem rootGroup_le_FS {s : ℤ} {j : Fin (Tag.rank .G2)} {k : ℕ} {β : Fin (Tag.rank .G2) → ℤ}
    (h : β ∈ FSet s j k) : twistedRootGroup σ β ≤ FS σ s j k :=
  le_iSup₂_of_le (f := fun β (_ : β ∈ FSet s j k) => twistedRootGroup σ β) β h le_rfl

theorem FS_mono (s : ℤ) (j : Fin (Tag.rank .G2)) {k l : ℕ} (hkl : l ≤ k) :
    FS σ s j k ≤ FS σ s j l :=
  iSup₂_le fun _ h => rootGroup_le_FS ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem FS_four {s : ℤ} (hs : s = 1 ∨ s = -1) (j : Fin (Tag.rank .G2)) : FS σ s j 4 = ⊥ :=
  eq_bot_iff.2 (iSup₂_le fun β h => by
    have := (root_facts_s j hs h.1).1 h.2.1
    have := h.2.2
    push_cast at this
    omega)

include hσ in
/-- commutator of two root-group elements, given the cone condition -/
theorem comm_gen {δ γ : Fin (Tag.rank .G2) → ℤ} (hδ : IsRoot .G2 δ) (hγ : IsRoot .G2 γ)
    (hne : δ ≠ -γ) {S : Set (Fin (Tag.rank .G2) → ℤ)}
    (hcone : ∀ a b : ℕ, 0 < a → 0 < b → IsRoot .G2 (a • δ + b • γ) → a • δ + b • γ ∈ S)
    {x y : twistedGroup σ} (hx : x ∈ twistedRootGroup σ δ) (hy : y ∈ twistedRootGroup σ γ) :
    ⁅x, y⁆ ∈ ⨆ ε ∈ S, twistedRootGroup σ ε := by
  have hδ' : δ ∈ (twistedDatum σ).roots := by rw [twistedDatum_roots]; exact hδ
  have hγ' : γ ∈ (twistedDatum σ).roots := by rw [twistedDatum_roots]; exact hγ
  have hext := twistedDatum_steinbergExtras σ hσ
  have hE := twistedDatum_rootGroupCommutators σ
  by_cases hli : LinIndepPair δ γ
  · refine (iSup₂_le fun ε hε => ?_ : ⨆ ε ∈ openCone (twistedDatum σ).roots δ γ,
      (twistedDatum σ).rootGroup ε ≤ _) (hext.commutator_mem δ hδ' γ hγ' hli x hx y hy)
    obtain ⟨hεr, a, b, ha, hb, rfl⟩ := hε
    have hεr' : IsRoot .G2 (a • δ + b • γ) := by rw [twistedDatum_roots] at hεr; exact hεr
    exact le_iSup₂_of_le (f := fun ε (_ : ε ∈ S) => twistedRootGroup σ ε) _
      (hcone a b ha hb hεr') le_rfl
  · rcases OfCartan.proportional (twistedDatum σ).isFiniteType hδ' hγ' hli with h | h | h | h | h | h
    · subst h
      have h' : ⁅x, y⁆ ∈ ⁅(twistedDatum σ).rootGroup δ, (twistedDatum σ).rootGroup δ⁆ :=
        Subgroup.commutator_mem_commutator hx hy
      rw [hE.commutator_eq_bot δ hδ' (two_smul_notMem_roots rfl hδ'), Subgroup.mem_bot] at h'
      rw [h']; exact one_mem _
    · exact absurd h hne
    · exact absurd h (no_two_smul hδ hγ).1
    · exact absurd h (no_two_smul hδ hγ).2
    · exact absurd h (no_two_smul hγ hδ).1
    · exact absurd h (no_two_smul hγ hδ).2

end CFSG.LeanEval.Ore.TrialityD4Core
