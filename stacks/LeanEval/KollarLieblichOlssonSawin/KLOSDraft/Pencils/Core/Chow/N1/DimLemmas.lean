module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Defs
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Irreducible
public import Mathlib.Order.KrullDimension

set_option maxSynthPendingDepth 3

/-!
# Chains of irreducible closed sets in an irreducible space of finite dimension

Pure topology/order theory used to derive the dimension statements of `N1/Geometry.lean` from
`dim X_K = d + 1`.
-/

@[expose] public noncomputable section

open TopologicalSpace Order

namespace KLOS.Chow.N1

variable {T : Type*} [TopologicalSpace T]

/-- In an irreducible space of dimension `d + 1`, a chain of irreducible closed sets whose last
member lies in a proper subset has length `≤ d`. -/
theorem chain_length_le [IrreducibleSpace T] {d : ℕ}
    (hT : topologicalKrullDim T = (d + 1 : ℕ)) (p : LTSeries (IrreducibleCloseds T)) (S : Set T)
    (hS : (p.last : Set T) ⊆ S) (hne : S ≠ Set.univ) : p.length ≤ d := by
  let top : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
  have hlt : p.last < top := by
    refine lt_of_le_of_ne (fun x _ => Set.mem_univ x) ?_
    intro h
    apply hne
    apply Set.eq_univ_of_univ_subset
    have : (p.last : Set T) = Set.univ := congrArg (fun z : IrreducibleCloseds T => (z : Set T)) h
    exact this ▸ hS
  have h1 := LTSeries.length_le_krullDim (p.snoc top hlt)
  rw [RelSeries.snoc_length] at h1
  have h2 : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
    have := h1.trans (le_of_eq hT)
    exact_mod_cast this
  have : p.length + 1 ≤ d + 1 := Nat.cast_le.1 h2
  omega

/-- In an irreducible space of dimension `d + 1`, every subset of a closed proper subset has
dimension `≤ d`. -/
theorem dim_subset_le [IrreducibleSpace T] {d : ℕ} (hT : topologicalKrullDim T = (d + 1 : ℕ))
    (S : Set T) (hS : IsClosed S) (hne : S ≠ Set.univ) (U : Set T) (hUS : U ⊆ S) :
    topologicalKrullDim U ≤ d := by
  have hmap : StrictMono (IrreducibleCloseds.map (Subtype.val : U → T) continuous_subtype_val) :=
    IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun q => ?_
  have hlast : ((q.map _ hmap).last : Set T) ⊆ S := by
    have : (q.map _ hmap).last = IrreducibleCloseds.map (Subtype.val : U → T)
        continuous_subtype_val q.last := by simp
    rw [this, IrreducibleCloseds.coe_map]
    exact closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact hUS x.2) hS
  have h := chain_length_le hT (q.map _ hmap) S hlast hne
  have h' : q.length ≤ d := by simpa using h
  exact_mod_cast h'

/-- A closed subset of dimension `≥ n` carries a chain of irreducible closed sets of length `≥ n`
(viewed in the ambient space, with last member inside the subset). -/
theorem exists_chain_of_le_dim {B : Set T} (hB : IsClosed B) {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ topologicalKrullDim B) :
    ∃ p : LTSeries (IrreducibleCloseds T), n ≤ p.length ∧ (p.last : Set T) ⊆ B := by
  have hmap : StrictMono (IrreducibleCloseds.map (Subtype.val : B → T) continuous_subtype_val) :=
    IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal
  have hsub : ∀ Z : IrreducibleCloseds B,
      (IrreducibleCloseds.map (Subtype.val : B → T) continuous_subtype_val Z : Set T) ⊆ B := by
    intro Z
    rw [IrreducibleCloseds.coe_map]
    exact closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2) hB
  by_cases hex : ∃ q : LTSeries (IrreducibleCloseds B), n ≤ q.length
  · obtain ⟨q, hq⟩ := hex
    refine ⟨q.map _ hmap, by simpa using hq, ?_⟩
    simpa using hsub q.last
  · push Not at hex
    exfalso
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hne : Nonempty (IrreducibleCloseds B) := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        have : topologicalKrullDim B = ⊥ := Order.krullDim_eq_bot_iff.2 hempty
        rw [this] at h
        simp at h
      obtain ⟨z⟩ := hne
      exact absurd (hex (RelSeries.singleton _ z)) (by simp)
    · have hle : topologicalKrullDim B ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
        unfold topologicalKrullDim Order.krullDim
        refine iSup_le fun q => ?_
        have : q.length ≤ n - 1 := by have := hex q; omega
        exact_mod_cast this
      have h2 : (n : WithBot ℕ∞) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := h.trans hle
      have := Nat.cast_le.1 h2
      omega

end KLOS.Chow.N1

end
