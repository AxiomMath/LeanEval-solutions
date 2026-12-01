module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.VariantBasic

set_option maxSynthPendingDepth 3

/-!
# Admissible tuples and the configuration of the variant fundamental theorem (KLOS §2.2.3–2.2.6)
-/

@[expose] public noncomputable section

namespace KLOS.Variant

open Module Projectivization
open scoped LinearAlgebra.Projectivization

section Span

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The span of the points `D i`, `i ∈ S`. -/
def spnS (D : ℕ → ℙ K V) (S : Finset ℕ) : Submodule K V := S.sup fun i => (D i).submodule

/-- The span of the points `D 0, …, D n`. -/
def spn (D : ℕ → ℙ K V) (n : ℕ) : Submodule K V := spnS D (Finset.range (n + 1))

theorem le_spnS {D : ℕ → ℙ K V} {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    (D i).submodule ≤ spnS D S :=
  Finset.le_sup (f := fun i => (D i).submodule) hi

theorem spnS_le {D : ℕ → ℙ K V} {S : Finset ℕ} {W : Submodule K V}
    (h : ∀ i ∈ S, (D i).submodule ≤ W) : spnS D S ≤ W :=
  Finset.sup_le h

theorem spnS_mono {D : ℕ → ℙ K V} {S S' : Finset ℕ} (h : S ⊆ S') : spnS D S ≤ spnS D S' :=
  Finset.sup_mono h

theorem le_spn {D : ℕ → ℙ K V} {n i : ℕ} (hi : i ≤ n) : (D i).submodule ≤ spn D n :=
  le_spnS (Finset.mem_range.2 (by omega))

theorem spn_le {D : ℕ → ℙ K V} {n : ℕ} {W : Submodule K V}
    (h : ∀ i ≤ n, (D i).submodule ≤ W) : spn D n ≤ W :=
  spnS_le fun i hi => h i (by have := Finset.mem_range.1 hi; omega)

theorem spn_succ (D : ℕ → ℙ K V) (n : ℕ) : spn D (n + 1) = spn D n ⊔ (D (n + 1)).submodule := by
  unfold spn spnS
  rw [Finset.range_add_one (n := n + 1), Finset.sup_insert, sup_comm]

theorem spn_mono {D : ℕ → ℙ K V} {n m : ℕ} (h : n ≤ m) : spn D n ≤ spn D m :=
  spnS_mono (Finset.range_mono (by omega))

theorem spn_zero (D : ℕ → ℙ K V) : spn D 0 = (D 0).submodule := by
  simp [spn, spnS]

theorem spnS_congr {D D' : ℕ → ℙ K V} {S : Finset ℕ} (h : ∀ i ∈ S, D i = D' i) :
    spnS D S = spnS D' S :=
  Finset.sup_congr rfl fun i hi => by rw [h i hi]

theorem ln_le_spn {D : ℕ → ℙ K V} {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ln (D i) (D j) ≤ spn D n := sup_le (le_spn hi) (le_spn hj)

variable [FiniteDimensional K V]

theorem finrank_spnS_le (D : ℕ → ℙ K V) (S : Finset ℕ) : finrank K (spnS D S) ≤ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    have : spnS D ∅ = ⊥ := Finset.sup_empty
    rw [this]; simp
  | insert a S ha ih =>
    have : spnS D (insert a S) = (D a).submodule ⊔ spnS D S := Finset.sup_insert
    rw [this, Finset.card_insert_of_notMem ha]
    have := Submodule.finrank_add_le_finrank_add_finrank (D a).submodule (spnS D S)
    rw [finrank_submodule] at this
    omega

theorem finrank_spn_le (D : ℕ → ℙ K V) (n : ℕ) : finrank K (spn D n) ≤ n + 1 := by
  have := finrank_spnS_le D (Finset.range (n + 1))
  rw [Finset.card_range] at this
  exact this

/-- If `n + 1` points span a space of dimension `n + 1`, none lies in the span of a subset of the
others. -/
theorem not_le_spnS {D : ℕ → ℙ K V} {n : ℕ} (hD : finrank K (spn D n) = n + 1) {h : ℕ} (hh : h ≤ n)
    {S : Finset ℕ} (hS : S ⊆ (Finset.range (n + 1)).erase h) : ¬ (D h).submodule ≤ spnS D S := by
  intro hle
  have h1 : spn D n ≤ spnS D ((Finset.range (n + 1)).erase h) := by
    apply spn_le
    intro k hk
    by_cases hkh : k = h
    · subst hkh; exact hle.trans (spnS_mono hS)
    · exact le_spnS (Finset.mem_erase.2 ⟨hkh, Finset.mem_range.2 (by omega)⟩)
  have h2 := Submodule.finrank_mono h1
  have h3 := finrank_spnS_le D ((Finset.range (n + 1)).erase h)
  rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega))] at h3
  simp at h3
  omega

end Span

section Cfg

variable {k₁ V₁ k₂ V₂ : Type*} [Field k₁] [AddCommGroup V₁] [Module k₁ V₁] [Field k₂]
  [AddCommGroup V₂] [Module k₂ V₂]

/-- A pair of distinct points is *good* if the line through them lies in `L`. -/
def GoodL (L : Set (Submodule k₁ V₁)) (p q : ℙ k₁ V₁) : Prop := p ≠ q ∧ ln p q ∈ L

theorem GoodL.symm {L : Set (Submodule k₁ V₁)} {p q : ℙ k₁ V₁} (h : GoodL L p q) : GoodL L q p :=
  ⟨h.1.symm, by rw [ln_comm]; exact h.2⟩

/-- The data of §2.2: a bijection `φ` of the projective spaces, a set `L` of lines of the first
space, for each `l ∈ L` the linear subspace `T l` which is the image of `l`, and the
one-parameter cofiniteness property of `L` (KLOS Z5). -/
structure Cfg (k₁ V₁ k₂ V₂ : Type*) [Field k₁] [AddCommGroup V₁] [Module k₁ V₁] [Field k₂]
    [AddCommGroup V₂] [Module k₂ V₂] where
  φ : ℙ k₁ V₁ ≃ ℙ k₂ V₂
  L : Set (Submodule k₁ V₁)
  T : Submodule k₁ V₁ → Submodule k₂ V₂
  hL : ∀ l ∈ L, finrank k₁ l = 2
  hT : ∀ l ∈ L, φ '' projPoints l = projPoints (T l)
  hcof : ∀ (A : ℙ k₁ V₁) (m : Submodule k₁ V₁), finrank k₁ m = 2 → ¬ A.submodule ≤ m →
    (∃ X0 : ℙ k₁ V₁, X0.submodule ≤ m ∧ GoodL L A X0) →
    (projPoints m \ {X | GoodL L A X}).Finite

namespace Cfg

variable (C : Cfg k₁ V₁ k₂ V₂)

theorem phi_le_T {l : Submodule k₁ V₁} (hl : l ∈ C.L) {p : ℙ k₁ V₁} (hp : p.submodule ≤ l) :
    (C.φ p).submodule ≤ C.T l := by
  have : C.φ p ∈ C.φ '' projPoints l := ⟨p, hp, rfl⟩
  rw [C.hT l hl] at this
  exact this

theorem le_of_phi_le_T {l : Submodule k₁ V₁} (hl : l ∈ C.L) {p : ℙ k₁ V₁}
    (hp : (C.φ p).submodule ≤ C.T l) : p.submodule ≤ l := by
  have : C.φ p ∈ projPoints (C.T l) := hp
  rw [← C.hT l hl] at this
  obtain ⟨p', hp', hpp⟩ := this
  rw [C.φ.injective hpp] at hp'
  exact hp'

theorem phi_le_T_iff {l : Submodule k₁ V₁} (hl : l ∈ C.L) {p : ℙ k₁ V₁} :
    (C.φ p).submodule ≤ C.T l ↔ p.submodule ≤ l :=
  ⟨C.le_of_phi_le_T hl, C.phi_le_T hl⟩

theorem symm_le_of_le_T {l : Submodule k₁ V₁} (hl : l ∈ C.L) {ρ : ℙ k₂ V₂}
    (hρ : ρ.submodule ≤ C.T l) : (C.φ.symm ρ).submodule ≤ l :=
  C.le_of_phi_le_T hl (by simpa using hρ)

theorem two_le_finrank_T [FiniteDimensional k₂ V₂] {p q : ℙ k₁ V₁} (h : GoodL C.L p q) :
    2 ≤ finrank k₂ (C.T (ln p q)) :=
  two_le_finrank_of_ne (fun e => h.1 (C.φ.injective e))
    (C.phi_le_T h.2 (left_le_ln _ _)) (C.phi_le_T h.2 (right_le_ln _ _))

/-- Admissible tuples (KLOS 2.2.4). -/
def Adm (D : ℕ → ℙ k₁ V₁) (n : ℕ) : Prop :=
  (∀ i ≤ n, ∀ j ≤ n, i ≠ j → GoodL C.L (D i) (D j)) ∧ finrank k₁ (spn D n) = n + 1

/-- `Q` is `D`-good (KLOS 2.2.5). -/
def GoodAll (D : ℕ → ℙ k₁ V₁) (n : ℕ) (Q : ℙ k₁ V₁) : Prop := ∀ i ≤ n, GoodL C.L (D i) Q

/-- The subspaces `W_s(D)` (KLOS 2.2.6). -/
def W (D : ℕ → ℙ k₁ V₁) : ℕ → Submodule k₂ V₂
  | 0 => (C.φ (D 0)).submodule
  | s + 1 => W D s ⊔ C.T (ln (D s) (D (s + 1)))

theorem W_succ (D : ℕ → ℙ k₁ V₁) (s : ℕ) :
    C.W D (s + 1) = C.W D s ⊔ C.T (ln (D s) (D (s + 1))) := rfl

theorem W_mono (D : ℕ → ℙ k₁ V₁) {s t : ℕ} (h : s ≤ t) : C.W D s ≤ C.W D t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact ih.trans le_sup_left

theorem W_congr {D D' : ℕ → ℙ k₁ V₁} (s : ℕ) (h0 : D 0 = D' 0)
    (hl : ∀ t < s, ln (D t) (D (t + 1)) = ln (D' t) (D' (t + 1))) : C.W D s = C.W D' s := by
  induction s with
  | zero => simp [W, h0]
  | succ s ih =>
    rw [W_succ, W_succ, ih (fun t ht => hl t (by omega)), hl s (by omega)]

theorem W_update_lt (D : ℕ → ℙ k₁ V₁) {i k : ℕ} (hk : k < i) (X : ℙ k₁ V₁) :
    C.W (Function.update D i X) k = C.W D k := by
  apply C.W_congr
  · rw [Function.update_of_ne (by omega)]
  · intro t ht
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

theorem W_update_succ (D : ℕ → ℙ k₁ V₁) (m : ℕ) (X : ℙ k₁ V₁)
    (h : ln (D m) X = ln (D m) (D (m + 1))) :
    C.W (Function.update D (m + 1) X) (m + 1) = C.W D (m + 1) := by
  rw [W_succ, W_succ, C.W_update_lt D (Nat.lt_succ_self m), Function.update_of_ne (by omega),
    Function.update_self, h]

theorem phi_le_W {D : ℕ → ℙ k₁ V₁} {n : ℕ} (hg : ∀ t < n, GoodL C.L (D t) (D (t + 1)))
    {j : ℕ} (hj : j ≤ n) : (C.φ (D j)).submodule ≤ C.W D n := by
  induction n generalizing j with
  | zero => obtain rfl : j = 0 := by omega
            exact le_rfl
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact (ih (fun t ht => hg t (by omega)) (by omega)).trans (C.W_mono D (Nat.le_succ n))
    · obtain rfl : j = n + 1 := by omega
      rw [W_succ]
      exact (C.phi_le_T (hg n (by omega)).2 (right_le_ln _ _)).trans le_sup_right

end Cfg

end Cfg

end KLOS.Variant

end
