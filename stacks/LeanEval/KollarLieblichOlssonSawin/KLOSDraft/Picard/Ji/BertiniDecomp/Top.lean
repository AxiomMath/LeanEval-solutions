module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Topological helper lemmas for Ji's Lemma 2.13 (connectedness in codimension one)

Dimension of closed subsets via chains of irreducible closed subsets, and the combinatorial
consequence of "connected in codimension one": a closed noetherian set `Z`, all of whose
irreducible components have dimension `D` and which stays connected after removing any closed
subset of dimension `< D - 1`, is irreducible or has two components meeting in a closed
irreducible set of dimension `D - 1`.
-/

@[expose] public noncomputable section

open TopologicalSpace Topology Set

namespace KLOS.Ji.Top

variable {α : Type*} [TopologicalSpace α]

/-- Preimage of an irreducible closed set `S ⊆ Y` in the subspace `Y`. -/
def preimIC (Y : Set α) (S : IrreducibleCloseds α) (h : (S : Set α) ⊆ Y) :
    IrreducibleCloseds Y where
  carrier := Subtype.val ⁻¹' (S : Set α)
  isIrreducible' := by
    have h1 : IsIrreducible (Set.range (Set.inclusion h : S → Y)) := by
      haveI : IrreducibleSpace S := Subtype.irreducibleSpace S.isIrreducible
      have := (IrreducibleSpace.isIrreducible_univ S).image (Set.inclusion h)
        (continuous_inclusion h).continuousOn
      simpa [Set.image_univ] using this
    convert h1 using 1
    ext y
    simp only [mem_preimage, mem_range]
    constructor
    · intro hy; exact ⟨⟨y.1, hy⟩, rfl⟩
    · rintro ⟨x, rfl⟩; exact x.2
  isClosed' := S.isClosed.preimage continuous_subtype_val

theorem image_preimIC (Y : Set α) (S : IrreducibleCloseds α) (h : (S : Set α) ⊆ Y) :
    Subtype.val '' (preimIC Y S h : Set Y) = S := by
  show Subtype.val '' (Subtype.val ⁻¹' (S : Set α)) = S
  rw [Subtype.image_preimage_coe, inter_eq_right.2 h]

theorem preimIC_lt (Y : Set α) {S T : IrreducibleCloseds α} (hS : (S : Set α) ⊆ Y)
    (hT : (T : Set α) ⊆ Y) (hST : S < T) : preimIC Y S hS < preimIC Y T hT := by
  refine lt_of_le_of_ne ?_ ?_
  · intro y hy; exact (le_of_lt hST) hy
  · intro heq
    have := congrArg (fun U : IrreducibleCloseds Y => Subtype.val '' (U : Set Y)) heq
    simp only [image_preimIC] at this
    exact hST.ne (SetLike.coe_injective this)

/-- A chain of irreducible closed sets of length `n` ending inside `Y` gives `n ≤ dim Y`. -/
theorem le_dim_of_chain {Y : Set α} {n : ℕ} (l : LTSeries (IrreducibleCloseds α))
    (hl : l.length = n) (hY : (l.last : Set α) ⊆ Y) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim Y := by
  have hle : ∀ i, (l i : Set α) ⊆ Y := fun i =>
    (show (l i : Set α) ⊆ l.last from l.monotone (Fin.le_last i)).trans hY
  let l' : LTSeries (IrreducibleCloseds Y) :=
    ⟨l.length, fun i => preimIC Y (l i) (hle i), fun i =>
      preimIC_lt Y _ _ (l.step i)⟩
  have := Order.LTSeries.length_le_krullDim l'
  rw [← hl]
  exact this

/-- Conversely a chain of length `n` in a closed `Y` exists when `n ≤ dim Y`. -/
theorem exists_chain_of_le_dim {Y : Set α} (hY : IsClosed Y) {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ topologicalKrullDim Y) :
    ∃ l : LTSeries (IrreducibleCloseds α), l.length = n ∧ (l.last : Set α) ⊆ Y := by
  obtain ⟨l', hl'⟩ := Order.le_krullDim_iff.1 h
  refine ⟨l'.map _ (IrreducibleCloseds.map_strictMono_of_isInducing
    (f := (Subtype.val : Y → α)) IsInducing.subtypeVal), by simpa using hl', ?_⟩
  rw [LTSeries.last_map]
  show closure (Subtype.val '' (l'.last : Set Y)) ⊆ Y
  exact closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact y.2) hY

/-- A proper closed subset `Y` of an irreducible closed `C` has `dim Y + 1 ≤ dim C`. -/
theorem succ_le_dim_of_ssubset {Y C : Set α} (hC : IsIrreducible C) (hCc : IsClosed C)
    (hYC : Y ⊂ C) (hY : IsClosed Y) {n : ℕ} (hn : (n : WithBot ℕ∞) ≤ topologicalKrullDim Y) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  obtain ⟨l, hl, hlast⟩ := exists_chain_of_le_dim hY hn
  let c : IrreducibleCloseds α := ⟨C, hC, hCc⟩
  have hlt : l.last < c := by
    refine lt_of_le_of_ne (hlast.trans hYC.subset) ?_
    intro h
    have : (l.last : Set α) = C := congrArg (fun U : IrreducibleCloseds α => (U : Set α)) h
    exact hYC.not_subset (this ▸ hlast)
  refine le_dim_of_chain (l.snoc c hlt) (by simp [hl]) ?_
  simp [RelSeries.last_snoc, c]

/-- If `dim Y ≥ n` for a finite union of closed sets, some piece has `dim ≥ n`. -/
theorem exists_le_dim_of_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {A : ι → Set α}
    (hA : ∀ i ∈ s, IsClosed (A i)) {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ topologicalKrullDim (⋃ i ∈ s, A i : Set α)) :
    ∃ i ∈ s, (n : WithBot ℕ∞) ≤ topologicalKrullDim (A i) := by
  have hcl : IsClosed (⋃ i ∈ s, A i : Set α) := hs.isClosed_biUnion hA
  obtain ⟨l, hl, hlast⟩ := exists_chain_of_le_dim hcl h
  have hirr : IsIrreducible (l.last : Set α) := l.last.isIrreducible
  classical
  rw [isIrreducible_iff_sUnion_isClosed] at hirr
  obtain ⟨u, hu, hsub⟩ := hirr (hs.toFinset.image A) (by
    intro u hu
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    exact hA i hi) (by
    refine hlast.trans ?_
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, mem_sUnion, mem_image]
    exact ⟨A i, ⟨i, hi, rfl⟩, hx⟩)
  simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  exact ⟨i, hi, le_dim_of_chain l hl hsub⟩

/-- An irreducible set inside a finite union of closed sets lies in one of them. -/
theorem IsIrreducible.exists_subset_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite)
    {A : ι → Set α} (hA : ∀ i ∈ s, IsClosed (A i)) {S : Set α} (hS : IsIrreducible S)
    (h : S ⊆ ⋃ i ∈ s, A i) : ∃ i ∈ s, S ⊆ A i := by
  classical
  rw [isIrreducible_iff_sUnion_isClosed] at hS
  obtain ⟨u, hu, hsub⟩ := hS (hs.toFinset.image A) (by
    intro u hu
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    exact hA i hi) (by
    refine h.trans ?_
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, mem_sUnion, mem_image]
    exact ⟨A i, ⟨i, hi, rfl⟩, hx⟩)
  simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  exact ⟨i, hi, hsub⟩

/-- A nonempty open subset of an irreducible space is irreducible. -/
theorem isIrreducible_of_isOpen {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace Y] {U : Set Y}
    (hU : IsOpen U) (hne : U.Nonempty) : IsIrreducible U := by
  refine ⟨hne, fun a b ha hb ⟨x, hxU, hxa⟩ ⟨y, hyU, hyb⟩ => ?_⟩
  have := (PreirreducibleSpace.isPreirreducible_univ (X := Y)) (U ∩ a) (U ∩ b)
    (hU.inter ha) (hU.inter hb) ⟨x, trivial, hxU, hxa⟩ ⟨y, trivial, hyU, hyb⟩
  obtain ⟨z, -, ⟨hz1, hz2⟩, ⟨-, hz3⟩⟩ := this
  exact ⟨z, hz1, hz2, hz3⟩

section Comps

variable [NoetherianSpace α]

/-- The irreducible components of the closed set `Z` (maximal irreducible subsets). -/
def Comps (Z : Set α) : Set (Set α) :=
  {C | Maximal (fun S : Set α => S ⊆ Z ∧ IsIrreducible S) C}

theorem exists_comp_superset {Z : Set α} (hZ : IsClosed Z) {S : Set α} (hSZ : S ⊆ Z)
    (hS : IsIrreducible S) : ∃ C ∈ Comps Z, S ⊆ C := by
  obtain ⟨S0, hfin, hcl, hirr, hZeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have key : ∀ S : Set α, S ⊆ Z → IsIrreducible S → ∃ t ∈ S0, S ⊆ t := by
    intro S hSZ hS
    obtain ⟨t, ht, hst⟩ := IsIrreducible.exists_subset_biUnion hfin (A := id) hcl hS
      (by rw [hZeq, sUnion_eq_biUnion] at hSZ; exact hSZ)
    exact ⟨t, ht, hst⟩
  obtain ⟨t, ht, hst⟩ := key S hSZ hS
  obtain ⟨t', htt', hmax⟩ := hfin.exists_le_maximal ht
  refine ⟨t', ⟨⟨?_, hirr t' hmax.1⟩, ?_⟩, hst.trans htt'⟩
  · rw [hZeq]; exact subset_sUnion_of_mem hmax.1
  · rintro u ⟨huZ, hu⟩ ht'u
    obtain ⟨t'', ht'', hut''⟩ := key u huZ hu
    exact hut''.trans (hmax.2 ht'' (ht'u.trans hut''))
theorem Comps.isClosed {Z : Set α} (hZ : IsClosed Z) {C : Set α} (hC : C ∈ Comps Z) :
    IsClosed C := by
  have h := hC.2 (y := closure C) ⟨closure_minimal hC.1.1 hZ, hC.1.2.closure⟩ subset_closure
  exact closure_subset_iff_isClosed.1 h

theorem Comps.finite {Z : Set α} (hZ : IsClosed Z) : (Comps Z).Finite := by
  obtain ⟨S0, hfin, hcl, hirr, hZeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine hfin.subset fun C hC => ?_
  have hsub : C ⊆ ⋃ t ∈ S0, id t := by
    have := hC.1.1; rw [hZeq, sUnion_eq_biUnion] at this; exact this
  obtain ⟨t, ht, hCt⟩ := IsIrreducible.exists_subset_biUnion hfin (A := id) hcl hC.1.2 hsub
  have htZ : t ⊆ Z := by rw [hZeq]; exact subset_sUnion_of_mem ht
  have := hC.2 ⟨htZ, hirr t ht⟩ hCt
  rwa [Set.Subset.antisymm hCt this]

theorem Comps.subset {Z C : Set α} (hC : C ∈ Comps Z) : C ⊆ Z := hC.1.1

theorem Comps.irreducible {Z C : Set α} (hC : C ∈ Comps Z) : IsIrreducible C := hC.1.2

theorem Comps.eq_of_subset {Z C C' : Set α} (hC : C ∈ Comps Z) (hC' : C' ∈ Comps Z)
    (h : C ⊆ C') : C = C' :=
  Set.Subset.antisymm h (hC.2 hC'.1 h)

lemma lt_of_lt_succ_of_le {x : WithBot ℕ∞} {m : ℕ} (h1 : x < ((m + 1 : ℕ) : WithBot ℕ∞))
    (h2 : (m : WithBot ℕ∞) ≤ x) : x = (m : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h2 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top => exact absurd h1 (by simp)
    | coe k =>
      have h1' : k < m + 1 := by exact_mod_cast h1
      have h2' : m ≤ k := by exact_mod_cast h2
      have : k = m := by omega
      subst this; rfl

lemma succ_le_of_lt {x : WithBot ℕ∞} {m : ℕ} (h : (m : WithBot ℕ∞) < x) :
    ((m + 1 : ℕ) : WithBot ℕ∞) ≤ x := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top => exact_mod_cast le_top
    | coe k =>
      have h' : m < k := by exact_mod_cast h
      exact_mod_cast h'

/-- **Combinatorial core of Ji, Lemma 2.13**: a closed noetherian set all of whose irreducible
components have dimension `D ≥ 1`, which stays connected after removing any closed subset of
dimension `< D - 1`, is irreducible or has two components meeting in an irreducible closed subset
of dimension `D - 1`. -/
theorem exists_meet {Z : Set α} (hZ : IsClosed Z) {D : ℕ} (hD : 1 ≤ D)
    (hdim : ∀ C ∈ Comps Z, topologicalKrullDim C = (D : WithBot ℕ∞))
    (hconn : ∀ T : Set α, IsClosed T → T ⊆ Z →
      topologicalKrullDim T < ((D - 1 : ℕ) : WithBot ℕ∞) → IsConnected (Z \ T))
    (hred : ¬ IsIrreducible Z) :
    ∃ C₁ ∈ Comps Z, ∃ C₂ ∈ Comps Z, C₁ ≠ C₂ ∧ ∃ Y : Set α, IsIrreducible Y ∧ IsClosed Y ∧
      Y ⊆ C₁ ∩ C₂ ∧ topologicalKrullDim Y = ((D - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  have hZne : Z.Nonempty := by
    have h0 := hconn ∅ isClosed_empty (empty_subset _) (by
      have : topologicalKrullDim (∅ : Set α) = ⊥ := by
        unfold topologicalKrullDim
        rw [Order.krullDim_eq_bot_iff]
        exact ⟨fun S => S.isIrreducible.nonempty.elim fun x hx => x.2.elim⟩
      rw [this]; exact WithBot.bot_lt_coe _)
    simpa using h0.nonempty
  by_contra H
  push Not at H
  have hfin := Comps.finite hZ
  -- step A
  have stepA : ∀ C₁ ∈ Comps Z, ∀ C₂ ∈ Comps Z, C₁ ≠ C₂ →
      topologicalKrullDim (C₁ ∩ C₂ : Set α) < ((D - 1 : ℕ) : WithBot ℕ∞) := by
    intro C₁ h₁ C₂ h₂ hne
    by_contra hnot
    rw [not_lt] at hnot
    obtain ⟨l, hl, hlast⟩ := exists_chain_of_le_dim ((Comps.isClosed hZ h₁).inter
      (Comps.isClosed hZ h₂)) hnot
    set Y : Set α := (l.last : Set α)
    have hYirr : IsIrreducible Y := l.last.isIrreducible
    have hYcl : IsClosed Y := l.last.isClosed
    have hge : ((D - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Y :=
      le_dim_of_chain l hl subset_rfl
    have hYC : Y ⊂ C₁ := by
      refine lt_of_le_of_ne (hlast.trans inter_subset_left) ?_
      intro heq
      have : C₁ ⊆ C₂ := heq ▸ (hlast.trans inter_subset_right)
      exact hne (Comps.eq_of_subset h₁ h₂ this)
    have hlt : topologicalKrullDim Y < ((D - 1 + 1 : ℕ) : WithBot ℕ∞) := by
      by_contra hn
      rw [not_lt] at hn
      have := succ_le_dim_of_ssubset (Comps.irreducible h₁) (Comps.isClosed hZ h₁) hYC hYcl hn
      rw [hdim C₁ h₁] at this
      have h' : (D + 1 : ℕ) ≤ D := by
        have := this
        rw [show D - 1 + 1 + 1 = D + 1 by omega] at this
        exact_mod_cast this
      omega
    exact H C₁ h₁ C₂ h₂ hne Y hYirr hYcl (subset_inter (hlast.trans inter_subset_left)
      (hlast.trans inter_subset_right) |> fun h => h) (lt_of_lt_succ_of_le hlt hge)
  -- step B: the union of the pairwise intersections
  let pairs : Set (Set α × Set α) := {p | p.1 ∈ Comps Z ∧ p.2 ∈ Comps Z ∧ p.1 ≠ p.2}
  have hpairs : pairs.Finite := (hfin.prod hfin).subset fun p hp => ⟨hp.1, hp.2.1⟩
  let T : Set α := ⋃ p ∈ pairs, (p.1 ∩ p.2)
  have hAcl : ∀ p ∈ pairs, IsClosed (p.1 ∩ p.2) := fun p hp =>
    (Comps.isClosed hZ hp.1).inter (Comps.isClosed hZ hp.2.1)
  have hTcl : IsClosed T := hpairs.isClosed_biUnion hAcl
  have hTZ : T ⊆ Z := by
    intro x hx
    simp only [T, mem_iUnion] at hx
    obtain ⟨p, hp, hx⟩ := hx
    exact Comps.subset hp.1 hx.1
  have hTdim : topologicalKrullDim T < ((D - 1 : ℕ) : WithBot ℕ∞) := by
    by_contra hnot
    rw [not_lt] at hnot
    obtain ⟨p, hp, hle⟩ := exists_le_dim_of_biUnion hpairs hAcl hnot
    exact absurd (stepA p.1 hp.1 p.2 hp.2.1 hp.2.2) (not_lt.2 hle)
  have hcon := hconn T hTcl hTZ hTdim
  -- step C: a component is not contained in `T`
  have hnotsub : ∀ C ∈ Comps Z, ¬ C ⊆ T := by
    intro C hC hCT
    obtain ⟨p, hp, hCp⟩ := IsIrreducible.exists_subset_biUnion hpairs hAcl
      (Comps.irreducible hC) hCT
    exact hp.2.2 ((Comps.eq_of_subset hC hp.1 (hCp.trans inter_subset_left)).symm.trans
      (Comps.eq_of_subset hC hp.2.1 (hCp.trans inter_subset_right)))
  have hcover : ∀ x ∈ Z, ∃ C ∈ Comps Z, x ∈ C := fun x hx => by
    obtain ⟨C, hC, hxC⟩ := exists_comp_superset hZ (singleton_subset_iff.2 hx)
      (isIrreducible_singleton)
    exact ⟨C, hC, hxC rfl⟩
  obtain ⟨x₀, hx₀⟩ := hZne
  obtain ⟨C₁, hC₁, -⟩ := hcover x₀ hx₀
  have hex2 : ∃ C₂ ∈ Comps Z, C₂ ≠ C₁ := by
    by_contra hno
    push Not at hno
    apply hred
    have : Z = C₁ := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨C, hC, hxC⟩ := hcover x hx
        rw [hno C hC] at hxC; exact hxC
      · exact Comps.subset hC₁
    rw [this]; exact Comps.irreducible hC₁
  obtain ⟨C₂, hC₂, hne⟩ := hex2
  let R : Set α := ⋃ C ∈ {C | C ∈ Comps Z ∧ C ≠ C₁}, C
  have hRcl : IsClosed R := (hfin.subset fun C hC => hC.1).isClosed_biUnion
    fun C hC => Comps.isClosed hZ hC.1
  have hinT : ∀ C ∈ Comps Z, C ≠ C₁ → ∀ x, x ∈ C₁ → x ∈ C → x ∈ T := by
    intro C hC hCne x hx1 hx2
    simp only [T, mem_iUnion]
    exact ⟨(C₁, C), ⟨hC₁, hC, hCne.symm⟩, hx1, hx2⟩
  have hpre := hcon.isPreconnected
  rw [isPreconnected_iff_subset_of_disjoint] at hpre
  have hres := hpre Rᶜ C₁ᶜ hRcl.isOpen_compl (Comps.isClosed hZ hC₁).isOpen_compl (by
    intro x hx
    by_cases h1 : x ∈ C₁
    · left
      intro hR
      simp only [R, mem_iUnion] at hR
      obtain ⟨C, hC, hxC⟩ := hR
      exact hx.2 (hinT C hC.1 hC.2 x h1 hxC)
    · right; exact h1) (by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro x ⟨hx, hxR, hx1⟩
    obtain ⟨C, hC, hxC⟩ := hcover x hx.1
    by_cases hCe : C = C₁
    · exact hx1 (hCe ▸ hxC)
    · exact hxR (by simp only [R, mem_iUnion]; exact ⟨C, ⟨hC, hCe⟩, hxC⟩))
  rcases hres with hres | hres
  · obtain ⟨x, hx2, hxT⟩ : ∃ x ∈ C₂, x ∉ T := by
      by_contra hno
      push Not at hno
      exact hnotsub C₂ hC₂ hno
    exact hres ⟨Comps.subset hC₂ hx2, hxT⟩ (subset_iUnion₂ (s := fun C (_ : C ∈ {C | C ∈ Comps Z ∧ C ≠ C₁}) => C) C₂ ⟨hC₂, hne⟩ hx2)
  · obtain ⟨x, hx1, hxT⟩ : ∃ x ∈ C₁, x ∉ T := by
      by_contra hno
      push Not at hno
      exact hnotsub C₁ hC₁ hno
    exact hres ⟨Comps.subset hC₁ hx1, hxT⟩ hx1

end Comps

end KLOS.Ji.Top

end
