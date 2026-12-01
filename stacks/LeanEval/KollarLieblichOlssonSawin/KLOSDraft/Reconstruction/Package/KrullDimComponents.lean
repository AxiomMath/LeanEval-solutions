module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.KrullDimension

set_option maxSynthPendingDepth 3

/-!
# Krull dimension of a space with all components of the same dimension

If every irreducible component `Z` of a topological space `T` satisfies `dim Z + 2 = d`, then
`dim T + 2 ≤ d` (a chain of irreducible closed sets lies in one irreducible component).
-/

@[expose] public noncomputable section

open TopologicalSpace Order

universe u

namespace KLOS

variable {T : Type u} [TopologicalSpace T]

theorem isIrreducible_of_isIrreducible_image_val (Z : Set T) (S : Set Z)
    (h : IsIrreducible (((↑) : Z → T) '' S)) : IsIrreducible S := by
  refine ⟨h.nonempty.of_image, fun u v hu hv hSu hSv => ?_⟩
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hu
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hv
  obtain ⟨x, hxS, hxU⟩ := hSu
  obtain ⟨y, hyS, hyV⟩ := hSv
  obtain ⟨_, ⟨z, hzS, rfl⟩, hzU, hzV⟩ := h.isPreirreducible U V hU hV
    ⟨_, ⟨x, hxS, rfl⟩, hxU⟩ ⟨_, ⟨y, hyS, rfl⟩, hyV⟩
  exact ⟨z, hzS, hzU, hzV⟩

theorem isIrreducible_preimage_val (Z : Set T) (D : IrreducibleCloseds T) (hD : (D : Set T) ⊆ Z) :
    IsIrreducible (((↑) : Z → T) ⁻¹' (D : Set T)) := by
  apply isIrreducible_of_isIrreducible_image_val
  rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 hD]
  exact D.2

/-- The preimage in a subspace `Z` of an irreducible closed subset `D ⊆ Z`. -/
def irreducibleClosedsOfSubset (Z : Set T) (D : IrreducibleCloseds T)
    (hD : (D : Set T) ⊆ Z) : IrreducibleCloseds Z :=
  { carrier := ((↑) : Z → T) ⁻¹' (D : Set T)
    isIrreducible' := isIrreducible_preimage_val Z D hD
    isClosed' := D.isClosed.preimage_val }

theorem irreducibleClosedsOfSubset_lt (Z : Set T) {D D' : IrreducibleCloseds T}
    (hD : (D : Set T) ⊆ Z) (hD' : (D' : Set T) ⊆ Z) (h : D < D') :
    irreducibleClosedsOfSubset Z D hD < irreducibleClosedsOfSubset Z D' hD' := by
  rw [lt_iff_le_and_ne] at h ⊢
  refine ⟨fun x hx => h.1 hx, fun he => h.2 ?_⟩
  have he' : (((↑) : Z → T) ⁻¹' (D : Set T)) = ((↑) : Z → T) ⁻¹' (D' : Set T) :=
    congrArg (fun A : IrreducibleCloseds Z => (A : Set Z)) he
  apply IrreducibleCloseds.ext
  have := congrArg (fun A : Set Z => ((↑) : Z → T) '' A) he'
  simpa only [Subtype.image_preimage_coe, Set.inter_eq_right.2 hD, Set.inter_eq_right.2 hD'] using this

theorem length_add_two_le {d : WithBot ℕ∞}
    (h : ∀ Z ∈ irreducibleComponents T, topologicalKrullDim Z + 2 = d)
    (p : LTSeries (IrreducibleCloseds T)) : (p.length : WithBot ℕ∞) + 2 ≤ d := by
  obtain ⟨Z, hZ, hsub⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (p.last : Set T) p.last.2
  have hle : ∀ i, (p i : Set T) ⊆ Z := fun i =>
    (show (p i : Set T) ⊆ p.last from p.monotone (Fin.le_last i)).trans hsub
  let q : LTSeries (IrreducibleCloseds Z) :=
    { length := p.length
      toFun := fun i => irreducibleClosedsOfSubset Z (p i) (hle i)
      step := fun i => irreducibleClosedsOfSubset_lt Z (hle _) (hle _) (p.step i) }
  have hq : (q.length : WithBot ℕ∞) ≤ topologicalKrullDim Z := LTSeries.length_le_krullDim q
  rw [← h Z hZ]
  exact add_le_add hq le_rfl

theorem enat_le_of_add_two_le (a b : ℕ∞) : a + 2 ≤ b + 2 → a ≤ b := by
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe <;> simp

/-- `dim T + 2 ≤ d` if all irreducible components have `dim + 2 = d`. -/
theorem topologicalKrullDim_add_two_le_of_components {d : WithBot ℕ∞}
    (h : ∀ Z ∈ irreducibleComponents T, topologicalKrullDim Z + 2 = d) :
    topologicalKrullDim T + 2 ≤ d := by
  rcases isEmpty_or_nonempty T with hT | hT
  · have : topologicalKrullDim T = ⊥ := by
      unfold topologicalKrullDim
      rw [Order.krullDim_eq_bot_iff]
      exact ⟨fun C => (C.2.nonempty.elim fun x _ => hT.false x)⟩
    rw [this]; simp
  · obtain ⟨x⟩ := hT
    obtain ⟨Z₀, hZ₀, hxZ₀⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      ({x} : Set T) isIrreducible_singleton
    haveI : Nonempty Z₀ := ⟨⟨x, hxZ₀ rfl⟩⟩
    have hd₀ := h Z₀ hZ₀
    haveI : Nonempty (IrreducibleCloseds Z₀) :=
      ⟨⟨closure {(⟨x, hxZ₀ rfl⟩ : Z₀)}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    haveI : Nonempty (IrreducibleCloseds T) :=
      ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    have hZ : topologicalKrullDim Z₀ = ((⨆ p : LTSeries (IrreducibleCloseds Z₀), (p.length : ℕ∞) :
        ℕ∞) : WithBot ℕ∞) := Order.krullDim_eq_iSup_length
    have hTd : topologicalKrullDim T = ((⨆ p : LTSeries (IrreducibleCloseds T), (p.length : ℕ∞) :
        ℕ∞) : WithBot ℕ∞) := Order.krullDim_eq_iSup_length
    set e : ℕ∞ := ⨆ p : LTSeries (IrreducibleCloseds Z₀), (p.length : ℕ∞) with he
    set s : ℕ∞ := ⨆ p : LTSeries (IrreducibleCloseds T), (p.length : ℕ∞) with hs
    have hdD : d = ((e + 2 : ℕ∞) : WithBot ℕ∞) := by
      rw [← hd₀, hZ]; norm_cast
    have key : ∀ p : LTSeries (IrreducibleCloseds T), (p.length : ℕ∞) + 2 ≤ e + 2 := by
      intro p
      have := length_add_two_le h p
      rw [hdD] at this
      apply WithBot.coe_le_coe.1
      simpa using this
    have h1 : s ≤ e := iSup_le fun p => enat_le_of_add_two_le _ _ (key p)
    rw [hTd, hdD]
    have : ((s + 2 : ℕ∞) : WithBot ℕ∞) ≤ ((e + 2 : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.2 (add_le_add h1 le_rfl)
    simpa using this

end KLOS

end
