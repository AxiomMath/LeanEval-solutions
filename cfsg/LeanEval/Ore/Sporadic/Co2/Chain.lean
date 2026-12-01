module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring

/-!
# Stabiliser chains: abstract counting

`L b k` is the pointwise stabiliser of the first `k` base points.  If a family of finite sets
`Y k` of points is hit by `L k`-translates of `b k` (witnesses) and `|G| ≤ ∏ |Y k|`, then the
`L k`-orbit of `b k` is exactly `Y k` and the pointwise stabiliser of all base points is trivial.
Conversely, any subgroup `C` is bounded by the product of sets `S k` containing the
`C ⊓ L k`-orbits of `b k`.
-/

public section

namespace CFSG.LeanEval.Ore.Chain

open scoped BigOperators

variable {G X : Type*} [Group G] [MulAction G X]

/-- Pointwise stabiliser of the base points `b 0, …, b (k-1)`. -/
def L (b : ℕ → X) (k : ℕ) : Subgroup G where
  carrier := {g | ∀ j < k, g • b j = b j}
  mul_mem' := by
    intro g h hg hh j hj
    rw [mul_smul, hh j hj, hg j hj]
  one_mem' := by intro j _; simp
  inv_mem' := by
    intro g hg j hj
    rw [inv_smul_eq_iff, hg j hj]

theorem mem_L {b : ℕ → X} {k : ℕ} {g : G} : g ∈ L b k ↔ ∀ j < k, g • b j = b j := Iff.rfl

variable [Finite G]

/-- Orbit–stabiliser step for a subgroup `H`. -/
theorem card_step (H : Subgroup G) (x : X) :
    Nat.card H = {y : X | ∃ h ∈ H, h • x = y}.ncard *
      Nat.card {g : G // g ∈ H ∧ g • x = x} := by
  have h := Subgroup.card_mul_index (MulAction.stabilizer H x)
  rw [MulAction.index_stabilizer] at h
  have e1 : Nat.card (MulAction.orbit H x) = {y : X | ∃ h ∈ H, h • x = y}.ncard := by
    rw [← Nat.card_coe_set_eq]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun y => by
      constructor
      · rintro ⟨⟨h, hh⟩, rfl⟩; exact ⟨h, hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩)
  have e2 : Nat.card (MulAction.stabilizer H x) = Nat.card {g : G // g ∈ H ∧ g • x = x} := by
    apply Nat.card_congr
    exact
      { toFun := fun s => ⟨s.1.1, s.1.2, s.2⟩
        invFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
        left_inv := fun s => rfl
        right_inv := fun s => rfl }
  rw [← e1, ← e2, mul_comm]
  exact h.symm


theorem mem_L_succ {b : ℕ → X} {k : ℕ} {g : G} :
    g ∈ L b (k + 1) ↔ g ∈ L b k ∧ g • b k = b k := by
  simp only [mem_L]
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact h1 j h
    · exact h2

theorem card_succ (b : ℕ → X) (C : Subgroup G) (k : ℕ) :
    Nat.card ↥(C ⊓ L b k) = {y : X | ∃ h ∈ C ⊓ L b k, h • b k = y}.ncard *
      Nat.card ↥(C ⊓ L b (k + 1)) := by
  rw [card_step (C ⊓ L b k) (b k)]
  congr 1
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun g => by
    rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_L_succ]
    tauto)

/-- Upper bound for a subgroup `C` from sets `S k` containing the orbits of `C ⊓ L k` on `b k`. -/
theorem card_le_prod (b : ℕ → X) (C : Subgroup G) (S : ℕ → Finset X) (m : ℕ)
    (hS : ∀ k < m, ∀ g ∈ C ⊓ L b k, g • b k ∈ S k) :
    ∀ d k, k + d = m → Nat.card ↥(C ⊓ L b k) ≤ Nat.card ↥(C ⊓ L b m) * ∏ j ∈ Finset.Ico k m, (S j).card := by
  intro d
  induction d with
  | zero => intro k hk; subst hk; simp
  | succ d ih =>
    intro k hk
    have h1 := ih (k + 1) (by omega)
    rw [card_succ b C k]
    have h2 : {y : X | ∃ h ∈ C ⊓ L b k, h • b k = y}.ncard ≤ (S k).card := by
      calc _ ≤ ((S k : Finset X) : Set X).ncard :=
            Set.ncard_le_ncard (by
              rintro y ⟨h, hh, rfl⟩
              exact hS k (by omega) h hh) (Finset.finite_toSet _)
        _ = (S k).card := Set.ncard_coe_finset _
    rw [Finset.prod_eq_prod_Ico_succ_bot (by omega)]
    calc _ ≤ (S k).card * (Nat.card ↥(C ⊓ L b m) * ∏ j ∈ Finset.Ico (k + 1) m, (S j).card) :=
          Nat.mul_le_mul h2 h1
      _ = _ := by ring


theorem L_zero (b : ℕ → X) : L b 0 = (⊤ : Subgroup G) := by
  ext g; simp [mem_L]


theorem numeric_chain (m : ℕ) (P o y : ℕ → ℕ) (hstep : ∀ k < m, P k = o k * P (k + 1))
    (hyo : ∀ k < m, y k ≤ o k) (hPpos : ∀ k, 0 < P k)
    (hcard : P 0 ≤ ∏ k ∈ Finset.range m, y k) :
    (∀ k < m, o k = y k) ∧ P m = 1 := by
  have hQs : ∀ k < m, ∏ j ∈ Finset.Ico k m, y j = y k * ∏ j ∈ Finset.Ico (k + 1) m, y j :=
    fun k hk => Finset.prod_eq_prod_Ico_succ_bot hk _
  have hLB : ∀ d k, k + d = m → ∏ j ∈ Finset.Ico k m, y j ≤ P k := by
    intro d
    induction d with
    | zero => intro k hk; subst hk; simpa using Nat.succ_le_of_lt (hPpos k)
    | succ d ih =>
      intro k hk
      rw [hQs k (by omega), hstep k (by omega)]
      exact Nat.mul_le_mul (hyo k (by omega)) (ih (k + 1) (by omega))
  have hQ0 : ∏ j ∈ Finset.Ico 0 m, y j = ∏ j ∈ Finset.range m, y j := by
    rw [Nat.Ico_zero_eq_range]
  have hE : ∀ k, k ≤ m → P k = ∏ j ∈ Finset.Ico k m, y j ∧ ∀ j < k, o j = y j := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, by simp⟩
      have := hLB m 0 (by omega)
      rw [hQ0] at this ⊢
      exact le_antisymm hcard this
    | succ k ih =>
      intro hk
      obtain ⟨hk1, hk2⟩ := ih (by omega)
      have hkm : k < m := by omega
      have hLB1 := hLB (m - (k + 1)) (k + 1) (by omega)
      have hy : 0 < y k := by
        by_contra h0
        have : y k = 0 := by omega
        rw [hQs k hkm, this] at hk1
        have := hPpos k
        simp at hk1
        omega
      set Q1 := ∏ j ∈ Finset.Ico (k + 1) m, y j with hQ1
      have h1 : o k * P (k + 1) = y k * Q1 := by rw [← hstep k hkm, hk1, hQs k hkm]
      have h2 : y k * Q1 ≤ y k * P (k + 1) := Nat.mul_le_mul_left _ hLB1
      have h3 : y k * P (k + 1) ≤ o k * P (k + 1) := Nat.mul_le_mul_right _ (hyo k hkm)
      have h4 : y k * P (k + 1) = o k * P (k + 1) := by omega
      have h5 : y k * Q1 = y k * P (k + 1) := by omega
      refine ⟨(Nat.eq_of_mul_eq_mul_left hy h5).symm, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact hk2 j h
      · exact (Nat.eq_of_mul_eq_mul_right (hPpos _) h4).symm
  refine ⟨fun k hk => (hE (k + 1) (by omega)).2 k (by omega), ?_⟩
  simpa using (hE m le_rfl).1


/-- Exactness: if `G` has witnesses for `Y k` and `|G| ≤ ∏ |Y k|`, the sets `Y k` are the orbits. -/
theorem chain_exact (b : ℕ → X) (m : ℕ) (Y : ℕ → Finset X)
    (hY : ∀ k < m, ∀ y ∈ Y k, ∃ g : G, g ∈ L (G := G) b k ∧ g • b k = y)
    (hcard : Nat.card G ≤ ∏ k ∈ Finset.range m, (Y k).card) :
    (∀ k < m, ∀ g : G, g ∈ L (G := G) b k → g • b k ∈ Y k) ∧ (∀ g : G, g ∈ L (G := G) b m → g = 1) := by
  classical
  have hTL : ∀ k, (⊤ : Subgroup G) ⊓ L (G := G) b k = L (G := G) b k := fun k => top_inf_eq _
  have hstep : ∀ k, Nat.card ↥(L (G := G) b k) = {y : X | ∃ h : G, h ∈ L (G := G) b k ∧ h • b k = y}.ncard *
      Nat.card ↥(L (G := G) b (k + 1)) := by
    intro k
    have := card_succ (G := G) b ⊤ k
    simpa [hTL] using this
  have hfin : ∀ k, {y : X | ∃ h : G, h ∈ L (G := G) b k ∧ h • b k = y}.Finite := fun k =>
    (Set.finite_range (fun g : G => g • b k)).subset (by
      rintro y ⟨h, _, rfl⟩; exact ⟨h, rfl⟩)
  have hyo : ∀ k < m, (Y k).card ≤ {y : X | ∃ h : G, h ∈ L (G := G) b k ∧ h • b k = y}.ncard := by
    intro k hk
    calc (Y k).card = ((Y k : Finset X) : Set X).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ _ := Set.ncard_le_ncard (by
          intro y hy
          obtain ⟨g, hg, hgy⟩ := hY k hk y hy
          exact ⟨g, hg, hgy⟩) (hfin k)
  have hP0 : Nat.card ↥(L (G := G) b 0) = Nat.card G := by
    rw [L_zero]; exact Subgroup.card_top
  obtain ⟨heq, hPm⟩ := numeric_chain m (fun k => Nat.card ↥(L (G := G) b k))
    (fun k => {y : X | ∃ h : G, h ∈ L (G := G) b k ∧ h • b k = y}.ncard) (fun k => (Y k).card)
    (fun k _ => hstep k) hyo (fun k => Nat.card_pos) (by rw [hP0]; exact hcard)
  refine ⟨fun k hk g hg => ?_, fun g hg => ?_⟩
  · have hsub : ((Y k : Finset X) : Set X) ⊆ {y : X | ∃ h : G, h ∈ L (G := G) b k ∧ h • b k = y} := by
      intro y hy
      obtain ⟨g, hg, hgy⟩ := hY k hk y hy
      exact ⟨g, hg, hgy⟩
    have hseteq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [Set.ncard_coe_finset, ← heq k hk]) (hfin k)
    have : g • b k ∈ {y : X | ∃ h : G, h ∈ L (G := G) b k ∧ h • b k = y} := ⟨g, hg, rfl⟩
    rw [← hseteq] at this
    exact_mod_cast this
  · have h1 : Nat.card ↥(L (G := G) b m) = 1 := hPm
    have : Subsingleton ↥(L (G := G) b m) := Nat.card_eq_one_iff_unique.1 h1 |>.1
    exact congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : ↥(L (G := G) b m)) 1)

end CFSG.LeanEval.Ore.Chain
