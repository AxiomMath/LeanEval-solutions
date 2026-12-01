module

public import StacksFrontier.Topology.Dimension.ClosedSubsetDimension
public import StacksFrontier.Topology.Dimension.KrullSupplement
public import StacksFrontier.Topology.Dimension.Krull
public import StacksFrontier.RingTheory.GeometricallyIntegral.NowhereDenseFibreAux
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober

set_option maxSynthPendingDepth 3

/-!
# A closed set missing the generic points of `Y` cuts the dimension of `Y` down

Purely topological (noetherian, sober, finite-dimensional). If `Y` is closed and `T` is closed
and contains no generic point of an irreducible component of `Y`, then
`dim (Y ∩ T) + 1 ≤ dim Y`.
-/

@[expose] public noncomputable section

open TopologicalSpace Set

namespace KLOS.Lsim.Avoid

variable {X : Type*} [TopologicalSpace X]

/-- A closed subset of a noetherian sober space is a finite union of closures of points. -/
theorem exists_finite_generics [QuasiSober X] [NoetherianSpace X] {Y : Set X} (hY : IsClosed Y) :
    ∃ E : Finset X, (∀ η ∈ E, η ∈ Y) ∧ ∀ x ∈ Y, ∃ η ∈ E, x ∈ closure ({η} : Set X) := by
  classical
  haveI : NoetherianSpace Y := inferInstance
  have hfin : (irreducibleComponents Y).Finite := NoetherianSpace.finite_irreducibleComponents
  have key : ∀ C : irreducibleComponents Y, ∃ η : X, η ∈ Y ∧
      IsGenericPoint η (Subtype.val '' (C : Set Y)) := by
    intro C
    have hirr : IsIrreducible (Subtype.val '' (C : Set Y)) :=
      C.2.1.image _ continuous_subtype_val.continuousOn
    have hcl : IsClosed (Subtype.val '' (C : Set Y)) :=
      hY.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ C.2)
    obtain ⟨η, hη⟩ := QuasiSober.sober hirr hcl
    exact ⟨η, by
      have : η ∈ Subtype.val '' (C : Set Y) := hη.mem
      obtain ⟨y, -, rfl⟩ := this
      exact y.2, hη⟩
  choose η hηY hηgen using key
  haveI : Finite (irreducibleComponents Y) := hfin.to_subtype
  haveI : Fintype (irreducibleComponents Y) := Fintype.ofFinite _
  refine ⟨Finset.univ.image η, ?_, ?_⟩
  · intro z hz
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.1 hz
    exact hηY C
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      ({⟨x, hx⟩} : Set Y) isIrreducible_singleton
    refine ⟨η ⟨C, hC⟩, Finset.mem_image.2 ⟨⟨C, hC⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    have : x ∈ Subtype.val '' C := ⟨⟨x, hx⟩, hxC rfl, rfl⟩
    have h2 := (hηgen ⟨C, hC⟩).def
    rw [← h2] at this
    exact this

/-- If `x` lies in `closure {η}` and `η ∉ T ∋ x`, the closure of `x` is strictly smaller in
dimension (when `X` is finite dimensional). -/
theorem topologicalKrullDim_closure_lt {x η : X} (hx : x ∈ closure ({η} : Set X)) {T : Set X}
    (hxT : x ∈ T) (hηT : η ∉ T) (hT : IsClosed T) (hdim : topologicalKrullDim X ≠ ⊤) :
    topologicalKrullDim (closure ({x} : Set X)) < topologicalKrullDim (closure ({η} : Set X)) := by
  let W : IrreducibleCloseds X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  let C : IrreducibleCloseds X := ⟨closure {η}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hle : W ≤ C := closure_minimal (singleton_subset_iff.2 hx) isClosed_closure
  have hne : W ≠ C := by
    intro h
    have : η ∈ closure ({x} : Set X) := by
      have : η ∈ (C : Set X) := subset_closure rfl
      rw [← h] at this
      exact this
    exact hηT ((closure_minimal (singleton_subset_iff.2 hxT) hT) this)
  refine topologicalKrullDim_lt_of_lt_irreducibleCloseds W C (lt_of_le_of_ne hle hne) ?_
  intro htop
  apply hdim
  have := topologicalKrullDim_subspace_le X (W : Set X)
  exact top_unique (htop ▸ this)


theorem withBot_add_one_le_succ {a : WithBot ℕ∞} {m : ℕ} (h : a + 1 ≤ ((m + 1 : ℕ) : WithBot ℕ∞)) :
    a ≤ (m : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by norm_cast
      rw [this] at h
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) := by simpa using h
      have h3 : (⊤ : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := WithBot.coe_le_coe.1 (by exact_mod_cast h')
      exact ENat.coe_ne_top (m + 1) (top_le_iff.1 h3)
    | coe a =>
      have : ((a + 1 : ℕ) : WithBot ℕ∞) ≤ ((m + 1 : ℕ) : WithBot ℕ∞) := by
        convert h using 1; norm_cast
      exact_mod_cast Nat.le_of_succ_le_succ (by exact_mod_cast this)

theorem withBot_add_one_le_of_lt {a b : WithBot ℕ∞} (h : a < b) : a + 1 ≤ b := by
  induction a using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h
    | coe b =>
      have h' : a < b := WithBot.coe_lt_coe.1 h
      have : a + 1 ≤ b := Order.add_one_le_of_lt h'
      exact_mod_cast this


theorem add_one_le_of_forall_closure [QuasiSober X] {S : Set X} (hS : IsClosed S)
    {D : WithBot ℕ∞} (h : ∀ x ∈ S, topologicalKrullDim (closure ({x} : Set X)) + 1 ≤ D) :
    topologicalKrullDim S + 1 ≤ D := by
  have hnn : ∀ x ∈ S, (0 : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({x} : Set X)) := by
    intro x _
    haveI : Nonempty (closure ({x} : Set X)) := ⟨⟨x, subset_closure rfl⟩⟩
    exact topologicalKrullDim_nonneg
  have hempty : (∀ x ∈ S, False) → topologicalKrullDim S + 1 ≤ D := by
    intro hno
    have : IsEmpty S := ⟨fun x => hno x x.2⟩
    rw [(topologicalKrullDim_eq_bot_iff_isEmpty S).2 this]
    simp
  induction D using WithBot.recBotCoe with
  | bot =>
    refine hempty fun x hx => ?_
    have := h x hx
    have h0 := hnn x hx
    have : (0 : WithBot ℕ∞) + 1 ≤ ⊥ := le_trans (add_le_add_left h0 1) this
    simp at this
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      induction hd : topologicalKrullDim S using WithBot.recBotCoe with
      | bot => simp
      | coe b => 
        induction b using ENat.recTopCoe with
        | top => simp
        | coe b => exact le_of_eq_of_le (by norm_cast) le_top |>.trans (by simp) 
    | coe n =>
      cases n with
      | zero =>
        refine hempty fun x hx => ?_
        have := h x hx
        have h0 := hnn x hx
        have : (0 : WithBot ℕ∞) + 1 ≤ ((0 : ℕ) : WithBot ℕ∞) := le_trans (add_le_add_left h0 1) (by simpa using this)
        norm_num at this
      | succ m =>
        have := topologicalKrullDim_le_of_forall_closure hS (d := (m : WithBot ℕ∞))
          (fun x hx => withBot_add_one_le_succ (by simpa using h x hx))
        have h2 := add_le_add_left this 1
        simpa using h2


/-- **Dimension drop.** If the closed set `T` contains no generic point of a component of the
closed set `Y`, then `dim (Y ∩ T) + 1 ≤ dim Y`. -/
theorem dim_inter_add_one_le [QuasiSober X] [NoetherianSpace X]
    (hdim : topologicalKrullDim X ≠ ⊤) {Y T : Set X} (hY : IsClosed Y) (hT : IsClosed T)
    {E : Finset X} (hEY : ∀ η ∈ E, η ∈ Y) (hEgen : ∀ x ∈ Y, ∃ η ∈ E, x ∈ closure ({η} : Set X))
    (hET : ∀ η ∈ E, η ∉ T) : topologicalKrullDim (Y ∩ T : Set X) + 1 ≤ topologicalKrullDim Y := by
  refine add_one_le_of_forall_closure (hY.inter hT) fun x hx => ?_
  obtain ⟨η, hηE, hxη⟩ := hEgen x hx.1
  have hlt := topologicalKrullDim_closure_lt hxη hx.2 (hET η hηE) hT hdim
  have hle : topologicalKrullDim (closure ({η} : Set X)) ≤ topologicalKrullDim Y :=
    topologicalKrullDim_le_of_subset (closure_minimal (singleton_subset_iff.2 (hEY η hηE)) hY)
  have h1 : topologicalKrullDim (closure ({x} : Set X)) + 1 ≤ topologicalKrullDim (closure ({η} : Set X)) :=
    withBot_add_one_le_of_lt hlt
  exact h1.trans hle

end KLOS.Lsim.Avoid

end
