module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Setup
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Block subgroups `A_c = ∏_{β i = c} T i` for a `G`-invariant block map `β`

General facts about the blocks of a `NonabSetup` used by the diagonal-type per-`M` bound
(`PerM.lean`): conjugation by `N` fixes every `T i`, conjugation permutes the blocks
(`exists_blockPerm`), the blocks commute and form an internal direct product of `N`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

variable {G : Type u} [Group G] {n : ℕ}

/-- The block subgroup `A_c = ⨆_{β i = c} T i`. -/
def blockSub (T : Fin n → Subgroup G) {b : ℕ} (β : Fin n → Fin b) (c : Fin b) : Subgroup G :=
  ⨆ (i : Fin n) (_ : β i = c), T i

variable {N : Subgroup G} {T : Fin n → Subgroup G}

/-- Conjugation by an element of `N` fixes each factor `T i`. -/
theorem NonabSetup.map_conj_of_mem (hS : NonabSetup N T) [Finite G] {a : G} (ha : a ∈ N) (i : Fin n) :
    (T i).map (MulAut.conj a).toMonoidHom = T i := by
  let S : Subgroup G :=
    { carrier := {a | ∀ i, ∀ x ∈ T i, a * x * a⁻¹ ∈ T i ∧ a⁻¹ * x * a ∈ T i}
      one_mem' := by intro i x hx; simpa using hx
      mul_mem' := by
        intro a b ha hb i x hx
        refine ⟨?_, ?_⟩
        · have := (ha i _ (hb i x hx).1).1
          simpa [mul_assoc] using this
        · have := (hb i _ (ha i x hx).2).2
          simpa [mul_assoc] using this
      inv_mem' := by
        intro a ha i x hx
        exact ⟨by simpa using (ha i x hx).2, by simpa using (ha i x hx).1⟩ }
  have hle : N ≤ S := by
    rw [← hS.iSup_eq, iSup_le_iff]
    intro j a haj i x hx
    by_cases hij : i = j
    · subst hij
      exact ⟨mul_mem (mul_mem haj hx) (inv_mem haj), mul_mem (mul_mem (inv_mem haj) hx) haj⟩
    · have hc := hS.comm i j hij x hx a haj
      have e1 : a * x * a⁻¹ = x := by rw [← hc]; group
      have e2 : a⁻¹ * x * a = x := by rw [mul_assoc, hc]; group
      exact ⟨by rw [e1]; exact hx, by rw [e2]; exact hx⟩
  have h := hle ha i
  change cjSub a (T i) = T i
  ext x
  rw [mem_cj]
  constructor
  · intro hx
    have := (h _ hx).1
    simpa [mul_assoc] using this
  · intro hx
    exact (h x hx).2

private theorem cjSub_inv_cjSub (g : G) (H : Subgroup G) : cjSub g (cjSub g⁻¹ H) = H := by
  rw [cj_cj, mul_inv_cancel, cj_one]

private theorem NonabSetup.cjSub_of_mem (hS : NonabSetup N T) [Finite G] {a : G} (ha : a ∈ N)
    (i : Fin n) : cjSub a (T i) = T i := hS.map_conj_of_mem ha i

/-- For each `y`, a map on blocks compatible with conjugation by `y`. -/
private theorem exists_blockMap [Finite G] (hS : NonabSetup N T) {b : ℕ} {β : Fin n → Fin b}
    (hsurj : Function.Surjective β) (hinv : BlockInvariant T β) (y : G) :
    ∃ g : Fin b → Fin b, ∀ i j, cjSub y (T i) = T j → g (β i) = β j := by
  choose π hπ using hS.perm y
  refine ⟨fun c => β (π (hsurj c).choose), fun i j hij => ?_⟩
  have h0 := (hsurj (β i)).choose_spec
  exact hinv y _ i (π _) j h0 (hπ _) hij

private theorem cjSub_blockSub_le [Finite G] (hS : NonabSetup N T) {b : ℕ} {β : Fin n → Fin b}
    {y : G} {g : Fin b → Fin b} (hg : ∀ i j, cjSub y (T i) = T j → g (β i) = β j) (c : Fin b) :
    cjSub y (blockSub T β c) ≤ blockSub T β (g c) := by
  unfold blockSub cjSub
  rw [Subgroup.map_iSup]
  refine iSup_le fun i => ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun hi => ?_
  obtain ⟨j, hj⟩ := hS.perm y i
  have := hg i j hj
  subst hi
  exact le_trans (le_of_eq hj) (le_iSup₂_of_le j this.symm le_rfl)

/-- Conjugation by `y` permutes the blocks, and the number of blocks moved is `movedBlocks`. -/
theorem exists_blockPerm [Finite G] (hS : NonabSetup N T) {b : ℕ} {β : Fin n → Fin b}
    (hsurj : Function.Surjective β) (hinv : BlockInvariant T β) (y : G) :
    ∃ σ : Equiv.Perm (Fin b),
      (∀ c, (blockSub T β c).map (MulAut.conj y).toMonoidHom = blockSub T β (σ c)) ∧
      Nat.card {c // σ c ≠ c} = movedBlocks T β y := by
  obtain ⟨g, hg⟩ := exists_blockMap hS hsurj hinv y
  obtain ⟨g', hg'⟩ := exists_blockMap hS hsurj hinv y⁻¹
  have hgg' : ∀ c, g' (g c) = c := by
    intro c
    obtain ⟨i, rfl⟩ := hsurj c
    obtain ⟨j, hj⟩ := hS.perm y i
    have hj : cjSub y (T i) = T j := hj
    rw [hg i j hj]
    refine hg' j i ?_
    rw [← hj, cj_cj, inv_mul_cancel, cj_one]
  have hg'g : ∀ c, g (g' c) = c := by
    intro c
    obtain ⟨i, rfl⟩ := hsurj c
    obtain ⟨j, hj⟩ := hS.perm y⁻¹ i
    have hj : cjSub y⁻¹ (T i) = T j := hj
    rw [hg' i j hj]
    refine hg j i ?_
    rw [← hj, cj_cj, mul_inv_cancel, cj_one]
  let σ : Equiv.Perm (Fin b) := ⟨g, g', hgg', hg'g⟩
  refine ⟨σ, fun c => ?_, ?_⟩
  · change cjSub y (blockSub T β c) = blockSub T β (g c)
    refine le_antisymm (cjSub_blockSub_le hS hg c) ?_
    have h1 := cjSub_blockSub_le hS hg' (g c)
    rw [hgg'] at h1
    have h2 := Subgroup.map_mono (f := (MulAut.conj y).toMonoidHom) h1
    change cjSub y _ ≤ cjSub y _ at h2
    rwa [cjSub_inv_cjSub] at h2
  · unfold movedBlocks
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    constructor
    · intro h
      obtain ⟨i, hi⟩ := hsurj c
      obtain ⟨j, hj⟩ := hS.perm y i
      refine ⟨i, j, hi, hj, ?_⟩
      have := hg i j hj
      rw [hi] at this
      intro hjc
      exact h (this.trans hjc)
    · rintro ⟨i, j, hi, hj, hne⟩ h
      have := hg i j hj
      rw [hi] at this
      exact hne (this.symm.trans h)

private theorem cjSub_conj_eq_iff (hS : NonabSetup N T) [Finite G] {a : G} (ha : a ∈ N) (y : G)
    (i j : Fin n) : cjSub (a⁻¹ * y * a) (T i) = T j ↔ cjSub y (T i) = T j := by
  have ha' : a⁻¹ ∈ N := inv_mem ha
  have e : cjSub (a⁻¹ * y * a) (T i) = cjSub a⁻¹ (cjSub y (T i)) := by
    rw [← cj_cj, ← cj_cj, hS.cjSub_of_mem ha]
  rw [e]
  constructor
  · intro h
    have := congrArg (cjSub a) h
    rwa [cjSub_inv_cjSub, hS.cjSub_of_mem ha] at this
  · intro h
    rw [h, hS.cjSub_of_mem ha']

/-- Moved blocks are unchanged by conjugating `y` by an element of `N`. -/
theorem movedBlocks_conj_of_mem [Finite G] (hS : NonabSetup N T) {b : ℕ} (β : Fin n → Fin b)
    {a : G} (ha : a ∈ N) (y : G) : movedBlocks T β (a⁻¹ * y * a) = movedBlocks T β y := by
  unfold movedBlocks
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
  constructor <;> rintro ⟨i, j, hi, hj, hne⟩ <;> refine ⟨i, j, hi, ?_, hne⟩
  · exact (cjSub_conj_eq_iff hS ha y i j).1 hj
  · exact (cjSub_conj_eq_iff hS ha y i j).2 hj

/-- Blocks `A_c` and `A_{c'}` commute for `c ≠ c'`. -/
theorem blockSub_comm [Finite G] (hS : NonabSetup N T) {b : ℕ} (β : Fin n → Fin b) {c c' : Fin b}
    (h : c ≠ c') : ∀ x ∈ blockSub T β c, ∀ y ∈ blockSub T β c', x * y = y * x := by
  have h1 : blockSub T β c ≤ Subgroup.centralizer (blockSub T β c' : Set G) := by
    unfold blockSub
    refine iSup₂_le fun i hi => ?_
    rw [Subgroup.le_centralizer_iff]
    refine iSup₂_le fun i' hi' => ?_
    rw [← Subgroup.le_centralizer_iff]
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    exact (hS.comm i i' (by rintro rfl; exact h (hi.symm.trans hi')) x hx z hz).symm
  intro x hx y hy
  exact (Subgroup.mem_centralizer_iff.1 (h1 hx) y hy).symm

/-- The blocks generate `N`. -/
theorem iSup_blockSub [Finite G] (hS : NonabSetup N T) {b : ℕ} {β : Fin n → Fin b}
    (hsurj : Function.Surjective β) : (⨆ c, blockSub T β c) = N := by
  rw [← hS.iSup_eq]
  refine le_antisymm (iSup_le fun c => iSup₂_le fun i _ => le_iSup T i) ?_
  exact iSup_le fun i => le_iSup_of_le (β i) (le_iSup₂_of_le i rfl le_rfl)

/-- A product of pairwise commuting subgroups has at most the product of the orders. -/
theorem card_iSup_le_prod {ι : Type*} [Fintype ι] [Finite G] (H : ι → Subgroup G)
    (hcomm : Pairwise fun i j : ι => ∀ x y : G, x ∈ H i → y ∈ H j → Commute x y) :
    Nat.card (⨆ i, H i : Subgroup G) ≤ ∏ i, Nat.card (H i) := by
  have hr := Subgroup.noncommPiCoprod_range (hcomm := hcomm)
  calc Nat.card (⨆ i, H i : Subgroup G)
      = Nat.card (Subgroup.noncommPiCoprod hcomm).range := by rw [hr]
    _ ≤ Nat.card (∀ i, H i) :=
        Nat.card_le_card_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
    _ = ∏ i, Nat.card (H i) := Nat.card_pi

/-- `N` is the internal direct product of the blocks. -/
theorem card_eq_prod_blockSub [Finite G] (hS : NonabSetup N T) {b : ℕ} {β : Fin n → Fin b}
    (hsurj : Function.Surjective β) : Nat.card N = ∏ c, Nat.card (blockSub T β c) := by
  classical
  have h1 : Nat.card N ≤ ∏ c, Nat.card (blockSub T β c) := by
    have := card_iSup_le_prod (blockSub T β)
      (fun c c' hcc' x y hx hy => blockSub_comm hS β hcc' x hx y hy)
    rwa [iSup_blockSub hS hsurj] at this
  have h2 : ∀ c, Nat.card (blockSub T β c) ≤ ∏ i : {i // β i = c}, Nat.card (T i) := by
    intro c
    have := card_iSup_le_prod (fun i : {i // β i = c} => T i)
      (fun i j hij x y hx hy => hS.comm i j (fun h => hij (Subtype.ext h)) x hx y hy)
    have e : (⨆ i : {i // β i = c}, T i) = blockSub T β c := by
      unfold blockSub
      rw [iSup_subtype']
    rwa [e] at this
  have h3 : ∏ c, ∏ i : {i // β i = c}, Nat.card (T i) = ∏ i, Nat.card (T i) := by
    rw [← Finset.prod_fiberwise Finset.univ β (fun i => Nat.card (T i))]
    refine Finset.prod_congr rfl fun c _ => ?_
    exact (Finset.prod_subtype (Finset.univ.filter fun i => β i = c) (p := fun i => β i = c)
      (fun x => by simp) (fun i => Nat.card (T i))).symm
  refine le_antisymm h1 ?_
  rw [hS.card_eq, ← h3]
  exact Finset.prod_le_prod' fun c _ => h2 c

/-- A permutation of `Fin b` moves at most `2 (b - #cycles)` points. -/
theorem card_moved_le_two_mul {b : ℕ} (σ : Equiv.Perm (Fin b)) :
    Nat.card {c // σ c ≠ c} ≤ 2 * (b - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))) := by
  classical
  set Q := Quotient (Equiv.Perm.SameCycle.setoid σ) with hQ
  haveI : Fintype Q := Fintype.ofFinite Q
  let f : Fin b → Q := fun x => Quotient.mk _ x
  set S : Q → Finset (Fin b) := fun c => Finset.univ.filter (fun x => f x = c) with hS
  set Mv : Finset (Fin b) := Finset.univ.filter (fun x => σ x ≠ x) with hMv
  have hq : Nat.card {c // σ c ≠ c} = Mv.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hb : b = ∑ c : Q, (S c).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset (Fin b)))
      (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)
    simpa [hS] using this
  have hq2 : Mv.card = ∑ c : Q, (Mv.filter (fun x => f x = c)).card :=
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Mv) (t := (Finset.univ : Finset Q))
      (fun _ _ => Finset.mem_univ _)
  have hpos : ∀ c : Q, 1 ≤ (S c).card := by
    intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact Finset.card_pos.2 ⟨x, by simp [hS, f]⟩
  have hcl : ∀ c : Q, (Mv.filter (fun x => f x = c)).card ≤ 2 * ((S c).card - 1) := by
    intro c
    have hsub : Mv.filter (fun x => f x = c) ⊆ S c := by
      intro x hx
      simp only [Finset.mem_filter, hS, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    by_cases h2 : 2 ≤ (S c).card
    · have := Finset.card_le_card hsub
      omega
    · have h1 : (S c).card = 1 := by have := hpos c; omega
      have : Mv.filter (fun x => f x = c) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        simp only [Finset.mem_filter, hMv, Finset.mem_univ, true_and] at hx
        have hxS : x ∈ S c := by simp [hS, hx.2]
        have hσS : σ x ∈ S c := by
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hx.2]
          exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ x))
        obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
        rw [hy, Finset.mem_singleton] at hxS hσS
        exact hx.1 (hσS.trans hxS.symm)
      rw [this]; simp
  have hsum : ∑ c : Q, (S c).card = ∑ c : Q, ((S c).card - 1) + Nat.card Q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := hpos c; omega
  rw [hq, hq2]
  calc _ ≤ ∑ c : Q, 2 * ((S c).card - 1) := Finset.sum_le_sum fun c _ => hcl c
    _ = 2 * ∑ c : Q, ((S c).card - 1) := by rw [Finset.mul_sum]
    _ ≤ _ := by omega

end NikolovSegal.RelComm
