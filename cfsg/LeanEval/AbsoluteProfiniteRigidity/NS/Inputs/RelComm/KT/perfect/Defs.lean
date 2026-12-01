module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.Datum
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.qss.Components

/-! # Perfect case of the fixed-generator Key Theorem: setup (NS12 §3.4)

`N` perfect quasi-minimal normal, `Z` central, `N/Z` a product of `n ≥ 3` simple groups; the
"components" of `N` are the `QSS.Comp.IsMinS N Z M`.  `movedComps N Z x` is the number of components
moved by conjugation with `x` (the `ε`-fixed-point-free property of NS12 is `ε·n ≤ movedComps`). -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

variable {G : Type u} [Group G]

/-- The number of components of `N` modulo `Z`. -/
noncomputable def ncomp (N Z : Subgroup G) : ℕ :=
  Nat.card {M : Subgroup G // QSS.Comp.IsMinS N Z M}

/-- The number of components of `N` moved by conjugation with `x`. -/
noncomputable def movedComps (N Z : Subgroup G) (x : G) : ℕ :=
  Nat.card {M : {M : Subgroup G // QSS.Comp.IsMinS N Z M} // QSS.Comp.cj x M ≠ M}

/-- The hypotheses of the perfect case. -/
structure PerfSetup (N Z : Subgroup G) : Prop where
  qmn : IsQMN N
  zof : IsZOf N Z
  central : ⁅Z, (⊤ : Subgroup G)⁆ = ⊥
  perf : ⁅N, N⁆ = N
  three : 3 ≤ ncomp N Z

theorem movedComps_conj (N Z : Subgroup G) [N.Normal] [Z.Normal] (x s : G) :
    movedComps N Z (s⁻¹ * x * s) = movedComps N Z x := by
  unfold movedComps
  let e : {M : Subgroup G // QSS.Comp.IsMinS N Z M} ≃ {M : Subgroup G // QSS.Comp.IsMinS N Z M} :=
    { toFun := fun M => ⟨QSS.Comp.cj s⁻¹ M, M.2.conj s⁻¹⟩
      invFun := fun M => ⟨QSS.Comp.cj s M, M.2.conj s⟩
      left_inv := fun M => Subtype.ext (QSS.Comp.cj_cj_inv s M)
      right_inv := fun M => Subtype.ext (QSS.Comp.cj_inv_cj s M) }
  refine (Nat.card_congr (Equiv.subtypeEquiv e (fun M => ?_))).symm
  have h1 : QSS.Comp.cj (s⁻¹ * x * s) (QSS.Comp.cj s⁻¹ M) =
      QSS.Comp.cj s⁻¹ (QSS.Comp.cj x M) := by
    rw [QSS.Comp.cj_cj, QSS.Comp.cj_cj]; congr 1; group
  show QSS.Comp.cj x M.1 ≠ M.1 ↔
    QSS.Comp.cj (s⁻¹ * x * s) (QSS.Comp.cj s⁻¹ M.1) ≠ QSS.Comp.cj s⁻¹ M.1
  rw [h1]
  constructor
  · intro h h'
    have := congrArg (QSS.Comp.cj s) h'
    rw [QSS.Comp.cj_cj_inv, QSS.Comp.cj_cj_inv] at this
    exact h this
  · intro h h'
    exact h (by rw [h'])

/-- Some generator moves at least a `1/m`-fraction of the components. -/
theorem exists_moving [Finite G] (N Z : Subgroup G) [N.Normal] [Z.Normal] (hZN : Z < N)
    (hZc : Z ≤ Subgroup.center G) (hperf : ⁅N, N⁆ = N)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    (h3 : 3 ≤ ncomp N Z) {m : ℕ} (g : Fin m → G) (hg : Subgroup.closure (Set.range g) = ⊤) :
    ∃ j, ncomp N Z ≤ m * movedComps N Z (g j) := by
  classical
  by_contra hno
  push Not at hno
  haveI : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let I := {M : Subgroup G // QSS.Comp.IsMinS N Z M}
  haveI : Fintype I := Fintype.ofFinite I
  let S : Fin m → Finset I := fun j => Finset.univ.filter fun M => QSS.Comp.cj (g j) M ≠ M
  have hS : ∀ j, (S j).card = movedComps N Z (g j) := by
    intro j
    simp only [movedComps, S]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hn : ncomp N Z = Fintype.card I := Nat.card_eq_fintype_card
  have hsum : (Finset.univ.biUnion S).card < Fintype.card I := by
    refine lt_of_le_of_lt Finset.card_biUnion_le ?_
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [hn] at *; omega
    · have : ∀ j, (S j).card * m < Fintype.card I := fun j => by
        rw [hS, mul_comm, ← hn]; exact hno j
      have h2 : ∀ j, (S j).card ≤ (Fintype.card I - 1) / m := fun j => by
        rw [Nat.le_div_iff_mul_le hm]; have := this j; omega
      calc ∑ j, (S j).card ≤ ∑ _j : Fin m, (Fintype.card I - 1) / m := Finset.sum_le_sum fun j _ => h2 j
        _ = m * ((Fintype.card I - 1) / m) := by simp
        _ ≤ Fintype.card I - 1 := Nat.mul_div_le _ _
        _ < Fintype.card I := by have : 3 ≤ Fintype.card I := hn ▸ h3; omega
  obtain ⟨M, hM⟩ : ∃ M : I, M ∉ Finset.univ.biUnion S := by
    by_contra hcon
    push Not at hcon
    have : Finset.univ.biUnion S = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [this] at hsum; simp at hsum
  have hfix : ∀ j, QSS.Comp.cj (g j) M = M := by
    intro j; by_contra hne
    exact hM (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, by simp [S, hne]⟩)
  have hall : ∀ x : G, QSS.Comp.cj x M = M := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top x
    let Stab : Subgroup G :=
      { carrier := {x | QSS.Comp.cj x M = M}
        mul_mem' := fun {a b} ha hb => by
          show QSS.Comp.cj (a * b) M = M
          rw [← QSS.Comp.cj_cj]; simp only [Set.mem_setOf_eq] at ha hb; rw [hb, ha]
        one_mem' := QSS.Comp.cj_one M.1
        inv_mem' := fun {a} ha => by
          show QSS.Comp.cj a⁻¹ M = M
          simp only [Set.mem_setOf_eq] at ha
          conv_lhs => rw [← ha]
          exact QSS.Comp.cj_inv_cj a M.1 }
    have : Subgroup.closure (Set.range g) ≤ Stab := by
      rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩; exact hfix j
    exact this hx
  have h3' : 2 ≤ Fintype.card I := by have := hn ▸ h3; omega
  obtain ⟨M', hM'⟩ : ∃ M' : I, M' ≠ M := by
    by_contra hc; push Not at hc
    have : Fintype.card I ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (hc a).trans (hc b).symm
    omega
  obtain ⟨x, hx⟩ := M.2.exists_cj hZN hZc hperf hmin M'.2
  exact hM' (Subtype.ext (hx ▸ (hall x).symm ▸ rfl))


/-! ### Block systems on the components -/

/-- The set of components of `N` modulo `Z`. -/
abbrev Comps (N Z : Subgroup G) : Type u := {M : Subgroup G // QSS.Comp.IsMinS N Z M}

/-- Conjugation action of `x` on the components. -/
def compCj (N Z : Subgroup G) [N.Normal] [Z.Normal] (x : G) (i : Comps N Z) : Comps N Z :=
  ⟨QSS.Comp.cj x i, i.2.conj x⟩

/-- `β : Comps N Z → Fin b` is a `G`-invariant block system (partition of the components into
`b` labelled blocks, permuted by conjugation). -/
def CompBlockInv (N Z : Subgroup G) [N.Normal] [Z.Normal] {b : ℕ} (β : Comps N Z → Fin b) : Prop :=
  ∀ (x : G) (i i' : Comps N Z), β i = β i' → β (compCj N Z x i) = β (compCj N Z x i')

/-- The number of blocks moved by conjugation with `y`. -/
noncomputable def compMovedBlocks (N Z : Subgroup G) [N.Normal] [Z.Normal] {b : ℕ}
    (β : Comps N Z → Fin b) (y : G) : ℕ :=
  Nat.card {c : Fin b // ∃ i, β i = c ∧ β (compCj N Z y i) ≠ c}

section blocks

variable (N Z : Subgroup G) [N.Normal] [Z.Normal] {b : ℕ} {β : Comps N Z → Fin b}

theorem compCj_mul (x y : G) (i : Comps N Z) :
    compCj N Z (x * y) i = compCj N Z x (compCj N Z y i) :=
  Subtype.ext (QSS.Comp.cj_cj x y i.1).symm

theorem compCj_one (i : Comps N Z) : compCj N Z 1 i = i := Subtype.ext (QSS.Comp.cj_one i.1)

/-- The induced action on the blocks. -/
noncomputable def blockAct (hs : Function.Surjective β) (x : G) (c : Fin b) : Fin b :=
  β (compCj N Z x (Classical.choose (hs c)))

theorem blockAct_spec (hs : Function.Surjective β) (hinv : CompBlockInv N Z β) (x : G)
    (i : Comps N Z) : β (compCj N Z x i) = blockAct N Z hs x (β i) :=
  hinv x _ _ (Classical.choose_spec (hs (β i))).symm

theorem blockAct_mul (hs : Function.Surjective β) (hinv : CompBlockInv N Z β) (x y : G)
    (c : Fin b) : blockAct N Z hs (x * y) c = blockAct N Z hs x (blockAct N Z hs y c) := by
  obtain ⟨i, rfl⟩ := hs c
  rw [← blockAct_spec N Z hs hinv, ← blockAct_spec N Z hs hinv, ← blockAct_spec N Z hs hinv,
    compCj_mul]

theorem blockAct_one (hs : Function.Surjective β) (hinv : CompBlockInv N Z β) (c : Fin b) :
    blockAct N Z hs 1 c = c := by
  obtain ⟨i, rfl⟩ := hs c
  rw [← blockAct_spec N Z hs hinv, compCj_one]

theorem compMovedBlocks_eq (hs : Function.Surjective β) (hinv : CompBlockInv N Z β) (y : G) :
    compMovedBlocks N Z β y = Nat.card {c : Fin b // blockAct N Z hs y c ≠ c} := by
  unfold compMovedBlocks
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
  constructor
  · rintro ⟨i, rfl, h⟩
    rwa [← blockAct_spec N Z hs hinv]
  · intro h
    obtain ⟨i, rfl⟩ := hs c
    exact ⟨i, rfl, by rwa [blockAct_spec N Z hs hinv]⟩

theorem compMovedBlocks_conj (hs : Function.Surjective β) (hinv : CompBlockInv N Z β) (x s : G) :
    compMovedBlocks N Z β (s⁻¹ * x * s) = compMovedBlocks N Z β x := by
  rw [compMovedBlocks_eq N Z hs hinv, compMovedBlocks_eq N Z hs hinv]
  let e : Fin b ≃ Fin b :=
    { toFun := blockAct N Z hs s
      invFun := blockAct N Z hs s⁻¹
      left_inv := fun c => by rw [← blockAct_mul N Z hs hinv]; simpa using blockAct_one N Z hs hinv c
      right_inv := fun c => by rw [← blockAct_mul N Z hs hinv]; simpa using blockAct_one N Z hs hinv c }
  refine Nat.card_congr (Equiv.subtypeEquiv e fun c => ?_)
  show _ ≠ _ ↔ _ ≠ _
  rw [blockAct_mul N Z hs hinv, blockAct_mul N Z hs hinv]
  have h1 : ∀ c, blockAct N Z hs s⁻¹ (blockAct N Z hs s c) = c := fun c => by
    rw [← blockAct_mul N Z hs hinv]; simpa using blockAct_one N Z hs hinv c
  have h2 : ∀ c, blockAct N Z hs s (blockAct N Z hs s⁻¹ c) = c := fun c => by
    rw [← blockAct_mul N Z hs hinv]; simpa using blockAct_one N Z hs hinv c
  have : blockAct N Z hs s⁻¹ (blockAct N Z hs x (blockAct N Z hs s c)) = c ↔
      blockAct N Z hs x (blockAct N Z hs s c) = blockAct N Z hs s c := by
    constructor
    · intro h
      have := congrArg (blockAct N Z hs s) h
      rwa [h2] at this
    · intro h
      rw [h, h1]
  exact not_congr this

/-- Some generator moves at least a `1/m`-fraction of the blocks of any `G`-invariant block system
with `≥ 2` blocks. -/
theorem exists_moving_blocks [Finite G] (hZN : Z < N)
    (hZc : Z ≤ Subgroup.center G) (hperf : ⁅N, N⁆ = N)
    (hmin : ∀ M : Subgroup G, M.Normal → Z ≤ M → M ≤ N → M = Z ∨ M = N)
    {m : ℕ} (g : Fin m → G) (hg : Subgroup.closure (Set.range g) = ⊤)
    (hb : 2 ≤ b) (hs : Function.Surjective β) (hinv : CompBlockInv N Z β) :
    ∃ j, b ≤ m * compMovedBlocks N Z β (g j) := by
  classical
  by_contra hno
  push Not at hno
  let S : Fin m → Finset (Fin b) := fun j => Finset.univ.filter fun c => blockAct N Z hs (g j) c ≠ c
  have hS : ∀ j, (S j).card = compMovedBlocks N Z β (g j) := by
    intro j
    rw [compMovedBlocks_eq N Z hs hinv]
    simp only [S]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : (Finset.univ.biUnion S).card < b := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp; omega
    · refine lt_of_le_of_lt Finset.card_biUnion_le ?_
      have h2 : ∀ j, (S j).card ≤ (b - 1) / m := fun j => by
        rw [Nat.le_div_iff_mul_le hm, hS j, mul_comm]; have := hno j; omega
      calc ∑ j, (S j).card ≤ ∑ _j : Fin m, (b - 1) / m := Finset.sum_le_sum fun j _ => h2 j
        _ = m * ((b - 1) / m) := by simp
        _ ≤ b - 1 := Nat.mul_div_le _ _
        _ < b := by omega
  obtain ⟨c, hc⟩ : ∃ c : Fin b, c ∉ Finset.univ.biUnion S := by
    by_contra hcon
    push Not at hcon
    have : Finset.univ.biUnion S = Finset.univ := Finset.eq_univ_of_forall hcon
    rw [this] at hsum; simp at hsum
  have hfix : ∀ j, blockAct N Z hs (g j) c = c := by
    intro j; by_contra hne
    exact hc (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, by simp [S, hne]⟩)
  have hall : ∀ x : G, blockAct N Z hs x c = c := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top x
    let Stab : Subgroup G :=
      { carrier := {x | blockAct N Z hs x c = c}
        mul_mem' := fun {a b'} ha hb' => by
          simp only [Set.mem_setOf_eq] at ha hb' ⊢
          rw [blockAct_mul N Z hs hinv, hb', ha]
        one_mem' := blockAct_one N Z hs hinv c
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_setOf_eq] at ha ⊢
          conv_lhs => rw [← ha]
          rw [← blockAct_mul N Z hs hinv]; simpa using blockAct_one N Z hs hinv c }
    have : Subgroup.closure (Set.range g) ≤ Stab := by
      rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩; exact hfix j
    exact this hx
  obtain ⟨c', hc'⟩ : ∃ c' : Fin b, c' ≠ c := by
    by_contra hcon; push Not at hcon
    have : Fintype.card (Fin b) ≤ 1 :=
      Fintype.card_le_one_iff.2 fun a a' => (hcon a).trans (hcon a').symm
    simp at this; omega
  obtain ⟨i0, rfl⟩ := hs c
  obtain ⟨i', rfl⟩ := hs c'
  obtain ⟨x, hx⟩ := i0.2.exists_cj hZN hZc hperf hmin i'.2
  apply hc'
  have : compCj N Z x i0 = i' := Subtype.ext hx
  rw [← this, blockAct_spec N Z hs hinv] at *
  exact hall x

end blocks

end NikolovSegal.RelComm
