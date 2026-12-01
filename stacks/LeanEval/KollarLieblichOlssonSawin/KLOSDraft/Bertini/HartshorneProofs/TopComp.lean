module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.TopAux

set_option maxSynthPendingDepth 3

/-!
# Dimensions of irreducible components of a space connected in dimension `c`

If `X` is a Noetherian space of finite dimension which is connected in dimension `c` and `Z ⊊ X`
is a proper closed subset of dimension `d`, then every irreducible component of `X` has dimension
`≥ min (c + 1) (d + 1)` (`min_le_dim_of_mem_irreducibleComponents`).  This replaces
equidimensionality in the proof of Hartshorne's connectedness theorem.
-/

@[expose] public noncomputable section

open Order TopologicalSpace

namespace KLOS.Bertini

theorem topologicalKrullDim_preimage_val {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : B ⊆ A) : topologicalKrullDim (Subtype.val ⁻¹' B : Set A) = topologicalKrullDim B := by
  let e : (Subtype.val ⁻¹' B : Set A) ≃ₜ B :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun b => ⟨⟨b.1, h b.2⟩, b.2⟩
      left_inv := fun a => rfl
      right_inv := fun b => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.isHomeomorph.topologicalKrullDim_eq

/-- A proper closed subset of an irreducible space of finite Krull dimension has strictly smaller
Krull dimension (adapted from `topologicalKrullDim_lt_of_isClosed_ne_univ` of `StacksDraft`). -/
theorem topologicalKrullDim_lt_of_closed_ne_univ {T : Type*} [TopologicalSpace T]
    [IrreducibleSpace T] {A : Set T} (hA : IsClosed A) (hne : A ≠ Set.univ)
    (hfin : topologicalKrullDim T < ⊤) :
    topologicalKrullDim A < topologicalKrullDim T := by
  let topT : IrreducibleCloseds T :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
  let : Nonempty (IrreducibleCloseds T) := ⟨topT⟩
  let : FiniteDimensionalOrder (IrreducibleCloseds T) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr inferInstance, ne_of_lt hfin⟩
  show Order.krullDim (IrreducibleCloseds A) < Order.krullDim (IrreducibleCloseds T)
  rw [Order.krullDim_eq_length_of_finiteDimensionalOrder (α := IrreducibleCloseds T)]
  refine Order.krullDim_lt_coe_iff.mpr fun l ↦ ?_
  let e : IrreducibleCloseds A ↪o IrreducibleCloseds T :=
    OrderEmbedding.ofMapLEIff
      (fun W ↦ ⟨Subtype.val '' (W : Set A),
        W.isIrreducible.image _ continuous_subtype_val.continuousOn,
        hA.isClosedEmbedding_subtypeVal.isClosedMap _ W.isClosed⟩)
      (fun W V ↦ Set.image_subset_image_iff Subtype.val_injective)
  have hlt : (l.map e e.strictMono).last < topT := by
    refine lt_of_le_not_ge (Set.subset_univ _) fun h ↦ hne ?_
    refine Set.eq_univ_of_univ_subset fun x hx ↦ ?_
    obtain ⟨y, _, rfl⟩ := h hx
    exact y.2
  exact Nat.lt_of_succ_le (LTSeries.longestOf_is_longest ((l.map e e.strictMono).snoc topT hlt))

/-- A proper closed subset of an irreducible set of finite dimension has strictly smaller
dimension. -/
theorem topologicalKrullDim_lt_of_ssubset {X : Type*} [TopologicalSpace X] {V C : Set X}
    (hV : IsClosed V) (hC : IsIrreducible C) (hVC : V ⊂ C)
    (hfin : topologicalKrullDim C < ⊤) : topologicalKrullDim V < topologicalKrullDim C := by
  haveI : IrreducibleSpace C := Subtype.irreducibleSpace hC
  have hA : IsClosed (Subtype.val ⁻¹' V : Set C) := hV.preimage continuous_subtype_val
  have hne : (Subtype.val ⁻¹' V : Set C) ≠ Set.univ := by
    intro h
    obtain ⟨x, hxC, hxV⟩ := Set.not_subset.1 hVC.2
    exact hxV (by simpa using (Set.eq_univ_iff_forall.1 h ⟨x, hxC⟩))
  have := topologicalKrullDim_lt_of_closed_ne_univ hA hne hfin
  rwa [topologicalKrullDim_preimage_val hVC.le] at this

theorem exists_nat_of_lt_top_of_natCast_lt {x : WithBot ℕ∞} {c : ℕ} (hx : x < ⊤)
    (hc : (c : WithBot ℕ∞) < x) : ∃ n : ℕ, x = n ∧ c < n := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd hc (not_lt_of_ge bot_le)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top => exact absurd hx (by simp)
    | coe n => exact ⟨n, rfl, by exact_mod_cast hc⟩

/-- Another component and a chain: in a space connected in dimension `c`, a component with a second
component meets some other component in a set of dimension `≥ c`. -/
theorem exists_comp_ne_dim_ge {X : Type*} [TopologicalSpace X] [NoetherianSpace X] {c : ℕ}
    (h : TopConnDim X c) {C C' : Set X} (hC : C ∈ irreducibleComponents X)
    (hC' : C' ∈ irreducibleComponents X) (hne : C' ≠ C) :
    ∃ B ∈ irreducibleComponents X, B ≠ C ∧
      (c : WithBot ℕ∞) ≤ topologicalKrullDim (C ∩ B : Set X) := by
  obtain ⟨-, -, hch⟩ := (topConnDim_iff_chain c).1 h
  have key : ∀ A, Relation.ReflTransGen
      (fun A B : Set X => A ∈ irreducibleComponents X ∧ B ∈ irreducibleComponents X ∧
        (c : WithBot ℕ∞) ≤ topologicalKrullDim (A ∩ B : Set X)) C A → A ≠ C →
      ∃ B ∈ irreducibleComponents X, B ≠ C ∧
        (c : WithBot ℕ∞) ≤ topologicalKrullDim (C ∩ B : Set X) := by
    intro A hA
    induction hA with
    | refl => intro h; exact absurd rfl h
    | tail hb hr ih =>
      rename_i b A'
      intro hA'
      by_cases hbC : b = C
      · rw [hbC] at hr
        exact ⟨A', hr.2.1, hA', hr.2.2⟩
      · exact ih hbC
  exact key C' (hch C hC C' hC') hne

/-- **Dimension of the components.**  `X` Noetherian of finite dimension, connected in dimension
`c`, `Z ⊊ X` closed of dimension `d`.  Then every irreducible component of `X` has dimension
`≥ min (c + 1) (d + 1)`. -/
theorem min_le_dim_of_mem_irreducibleComponents {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {c d : ℕ} (hX : TopConnDim X c) (hfin : topologicalKrullDim X < ⊤)
    {Z : Set X} (hZ : IsClosed Z) (hZne : Z ≠ Set.univ) (hZd : topologicalKrullDim Z = d) :
    ∀ C ∈ irreducibleComponents X,
      ((min (c + 1) (d + 1) : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  intro C hC
  have hCcl : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  have hCfin : topologicalKrullDim C < ⊤ :=
    lt_of_le_of_lt ((topologicalKrullDim_mono (Set.subset_univ C)).trans
      (topologicalKrullDim_univ X).le) hfin
  by_cases h : ∃ C' ∈ irreducibleComponents X, C' ≠ C
  · obtain ⟨C', hC', hne⟩ := h
    obtain ⟨B, hB, hBC, hle⟩ := exists_comp_ne_dim_ge hX hC hC' hne
    have hss : (C ∩ B) ⊂ C := by
      refine lt_of_le_of_ne Set.inter_subset_left fun heq => hBC ?_
      have hCB : C ≤ B := by rw [← heq]; exact Set.inter_subset_right
      exact (hC.eq_of_le hB.1 hCB).symm
    have hlt := topologicalKrullDim_lt_of_ssubset (hCcl.inter (isClosed_of_mem_irreducibleComponents B hB))
      hC.1 hss hCfin
    obtain ⟨n, hn, hcn⟩ := exists_nat_of_lt_top_of_natCast_lt hCfin (lt_of_le_of_lt hle hlt)
    rw [hn]
    exact_mod_cast (min_le_left _ _).trans (Nat.succ_le_of_lt hcn)
  · push Not at h
    have hCuniv : C = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      have : x ∈ ⋃₀ irreducibleComponents X := by
        rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨C', hC', hx⟩ := this
      rwa [h C' hC'] at hx
    have hss : Z ⊂ C := by
      rw [hCuniv]; exact lt_of_le_of_ne (Set.subset_univ Z) hZne
    have hlt := topologicalKrullDim_lt_of_ssubset hZ hC.1 hss hCfin
    rw [hZd] at hlt
    obtain ⟨n, hn, hcn⟩ := exists_nat_of_lt_top_of_natCast_lt hCfin hlt
    rw [hn]
    exact_mod_cast (min_le_right _ _).trans (Nat.succ_le_of_lt hcn)

end KLOS.Bertini

end
