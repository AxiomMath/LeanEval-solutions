module

public import LeanEval.Ore.Sporadic.Class.StepIneq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Stabiliser chain of base points from transversals

`chainL b j` is the pointwise stabiliser of `b 0, …, b (j-1)`.  If `ts j ⊆ chainL j` have
pairwise distinct images of `b j` and `∏ |ts j| = |G|`, then the transversals are complete.
-/

public section

namespace CFSG.LeanEval.Ore.Class

open scoped Classical

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- Pointwise stabiliser of the first `j` base points. -/
@[expose] def chainL (b : ℕ → X) : ℕ → Subgroup G
  | 0 => ⊤
  | j + 1 => chainL b j ⊓ MulAction.stabilizer G (b j)

/-- Membership in `chainL b j`: `g` fixes each of `b 0, …, b (j-1)`. -/
theorem mem_chainL (b : ℕ → X) (j : ℕ) (g : G) :
    g ∈ chainL b j ↔ ∀ i < j, g • b i = b i := by
  induction j with
  | zero => simp [chainL]
  | succ j ih =>
    simp only [chainL, Subgroup.mem_inf, ih, MulAction.mem_stabilizer_iff]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

/-- Completeness of the transversals: if `ts j ⊆ chainL j` have distinct images of `b j` and
`∏ |ts j| = |G|`, then `chainL m` is trivial and every `h ∈ chainL j` factors as `t * h'` with
`t ∈ ts j`, `h' ∈ chainL (j+1)`. -/
theorem chain_complete (b : ℕ → X) (m : ℕ) (ts : ℕ → Finset G)
    (hmem : ∀ j < m, ∀ t ∈ ts j, t ∈ chainL (G := G) b j)
    (hinj : ∀ j < m, Set.InjOn (fun t => t • b j) (ts j : Set G))
    (hcard : Nat.card G = ∏ j ∈ Finset.range m, (ts j).card) :
    (∀ h ∈ chainL (G := G) b m, h = 1) ∧
    ∀ j < m, ∀ h ∈ chainL (G := G) b j, ∃ t ∈ ts j, t⁻¹ * h ∈ chainL (G := G) b (j + 1) := by
  set c : ℕ → ℕ := fun j => Nat.card ↥(chainL (G := G) b j) with hc
  set s : ℕ → ℕ := fun j => (ts j).card with hs
  have hstep : ∀ j < m, s j * c (j + 1) ≤ c j ∧
      (s j * c (j + 1) = c j → ∀ h ∈ chainL (G := G) b j, ∃ t ∈ ts j,
        t⁻¹ * h ∈ MulAction.stabilizer G (b j)) :=
    fun j hj => step_ineq (chainL b j) (b j) (ts j) (hmem j hj) (hinj j hj)
  set P : ℕ → ℕ := fun j => ∏ i ∈ Finset.range j, s i with hP
  have hc0 : c 0 = Nat.card G := by
    simp only [hc, chainL]; exact Nat.card_congr (Subgroup.topEquiv).toEquiv
  have hQ : ∀ j ≤ m, P j * c j ≤ Nat.card G := by
    intro j
    induction j with
    | zero => intro _; simp [hP, hc0]
    | succ j ih =>
      intro hj
      have h1 := (hstep j (by omega)).1
      calc P (j + 1) * c (j + 1) = P j * (s j * c (j + 1)) := by
            simp only [hP, Finset.prod_range_succ]; ring
        _ ≤ P j * c j := Nat.mul_le_mul_left _ h1
        _ ≤ _ := ih (by omega)
  have hGpos : 0 < Nat.card G := Nat.card_pos
  have hPm : P m = Nat.card G := hcard.symm
  have hcm : c m = 1 := by
    have h1 := hQ m le_rfl
    have h2 : 0 < c m := Nat.card_pos
    rw [hPm] at h1
    nlinarith
  -- all steps are equalities
  have hQmono : ∀ j < m, P (j + 1) * c (j + 1) ≤ P j * c j := by
    intro j hj
    calc P (j + 1) * c (j + 1) = P j * (s j * c (j + 1)) := by
          simp only [hP, Finset.prod_range_succ]; ring
      _ ≤ P j * c j := Nat.mul_le_mul_left _ (hstep j hj).1
  have hQeq : ∀ j ≤ m, P j * c j = Nat.card G := by
    intro j hj
    have hge : ∀ k, k ≤ m → j ≤ k → P k * c k ≤ P j * c j := by
      intro k hk hjk
      induction k, hjk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hjk ih => exact (hQmono k (by omega)).trans (ih (by omega))
    have := hge m le_rfl hj
    rw [hPm, hcm] at this
    exact le_antisymm (hQ j hj) (by simpa using this)
  have hPpos : ∀ j, j ≤ m → 0 < P j := by
    intro j hj
    rcases Nat.eq_zero_or_pos (P j) with h | h
    · have := hQeq j hj
      rw [h] at this; omega
    · exact h
  have heq : ∀ j < m, s j * c (j + 1) = c j := by
    intro j hj
    have h1 := hQeq j (by omega)
    have h2 := hQeq (j + 1) (by omega)
    have : P j * (s j * c (j + 1)) = P j * c j := by
      calc P j * (s j * c (j + 1)) = P (j + 1) * c (j + 1) := by
            simp only [hP, Finset.prod_range_succ]; ring
        _ = P j * c j := by rw [h1, h2]
    exact Nat.eq_of_mul_eq_mul_left (hPpos j (by omega)) this
  refine ⟨?_, fun j hj h hh => ?_⟩
  · intro h hh
    have : Nat.card ↥(chainL (G := G) b m) = 1 := hcm
    rw [Nat.card_eq_one_iff_unique] at this
    obtain ⟨hsub, ⟨e⟩⟩ := this
    have := hsub.elim (⟨h, hh⟩ : ↥(chainL (G := G) b m)) 1
    exact congrArg Subtype.val this
  · obtain ⟨t, ht, hts⟩ := (hstep j hj).2 (heq j hj) h hh
    refine ⟨t, ht, ?_⟩
    simp only [chainL, Subgroup.mem_inf]
    exact ⟨(chainL b j).mul_mem ((chainL b j).inv_mem (hmem j hj t ht)) hh, hts⟩

end CFSG.LeanEval.Ore.Class
