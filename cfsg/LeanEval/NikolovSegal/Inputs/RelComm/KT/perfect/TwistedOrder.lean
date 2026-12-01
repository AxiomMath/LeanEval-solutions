module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-! # Ordering lemma (NS12, proof of Prop `thm`)

If `⟨σ₁,…,σ_L⟩` is transitive on a finite set `I` and `t ∈ I`, there is an injective rank function
`r : I → ℕ` (equivalently, a total order) with `t` the least element, such that every `s ≠ t` is
lowered by some `σⱼ` or `σⱼ⁻¹`. -/

@[expose] public section

namespace NikolovSegal.RelComm

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Adjacency: related by one generator or its inverse. -/
def genAdj {L : ℕ} (σ : Fin L → Equiv.Perm I) (s s' : I) : Prop :=
  ∃ j, σ j s = s' ∨ (σ j)⁻¹ s = s'

lemma genAdj_symm {L : ℕ} (σ : Fin L → Equiv.Perm I) : Symmetric (genAdj σ) := by
  rintro s s' ⟨j, h | h⟩
  · exact ⟨j, Or.inr (by simp [← h])⟩
  · exact ⟨j, Or.inl (by simp [← h])⟩

lemma reach_of_closure {L : ℕ} (σ : Fin L → Equiv.Perm I) (g : Equiv.Perm I)
    (hg : g ∈ Subgroup.closure (Set.range σ)) (s : I) :
    Relation.ReflTransGen (genAdj σ) s (g s) := by
  induction hg using Subgroup.closure_induction generalizing s with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Relation.ReflTransGen.single ⟨j, Or.inl rfl⟩
  | one => exact Relation.ReflTransGen.refl
  | mul x y _ _ hx hy =>
    exact (hy s).trans (hx (y s))
  | inv x _ hx =>
    have := hx ((x⁻¹ : Equiv.Perm I) s)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    haveI hs : Std.Symm (genAdj σ) := ⟨fun a b h => genAdj_symm σ h⟩
    exact symm_of (Relation.ReflTransGen (genAdj σ)) this

/-- Levels of the breadth-first search from `t`. -/
def bfsLvl {L : ℕ} (σ : Fin L → Equiv.Perm I) (t : I) : ℕ → Set I
  | 0 => {t}
  | n + 1 => bfsLvl σ t n ∪ {s | ∃ s', genAdj σ s s' ∧ s' ∈ bfsLvl σ t n}

/-- **Ordering lemma.** -/
theorem exists_rank_order {L : ℕ} (σ : Fin L → Equiv.Perm I)
    (htrans : ∀ s t : I, ∃ g ∈ Subgroup.closure (Set.range σ), g s = t) (t : I) :
    ∃ r : I → ℕ, Function.Injective r ∧ (∀ s, r t ≤ r s) ∧
      ∀ s, s ≠ t → ∃ j, r (σ j s) < r s ∨ r ((σ j)⁻¹ s) < r s := by
  classical
  have hreach : ∀ s, Relation.ReflTransGen (genAdj σ) t s := by
    intro s
    obtain ⟨g, hg, hgs⟩ := htrans s t
    have := reach_of_closure σ g hg s
    rw [hgs] at this
    haveI hs : Std.Symm (genAdj σ) := ⟨fun a b h => genAdj_symm σ h⟩
    exact symm_of (Relation.ReflTransGen (genAdj σ)) this
  have hlvl : ∀ s, ∃ n, s ∈ bfsLvl σ t n := by
    intro s
    induction hreach s with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, genAdj_symm σ hbc, hn⟩⟩
  let d : I → ℕ := fun s => Nat.find (hlvl s)
  have hd0 : ∀ s, d s = 0 → s = t := by
    intro s h
    have := Nat.find_spec (hlvl s)
    simpa [d, h, bfsLvl] using this
  have hdt : d t = 0 := Nat.le_zero.mp (Nat.find_min' (hlvl t) (by simp [bfsLvl]))
  have hstep : ∀ s, s ≠ t → ∃ s', genAdj σ s s' ∧ d s' < d s := by
    intro s hs
    have hpos : d s ≠ 0 := fun h => hs (hd0 s h)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hspec := Nat.find_spec (hlvl s)
    have hmin := Nat.find_min (hlvl s) (m := n) (by show n < d s; omega)
    change s ∈ bfsLvl σ t (d s) at hspec
    rw [hn] at hspec
    rcases hspec with h | ⟨s', hs', hmem⟩
    · exact absurd h hmin
    · refine ⟨s', hs', ?_⟩
      have : Nat.find (hlvl s') ≤ n := Nat.find_min' (hlvl s') hmem
      show Nat.find (hlvl s') < d s
      omega
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let r : I → ℕ := fun s => d s * Fintype.card I + (e s : ℕ)
  have hlt : ∀ s s', d s < d s' → r s < r s' := by
    intro s s' h
    have h1 := (e s).isLt
    have h2 : (d s + 1) * Fintype.card I ≤ d s' * Fintype.card I :=
      Nat.mul_le_mul_right _ h
    simp only [r]; nlinarith
  refine ⟨r, ?_, ?_, ?_⟩
  · intro s s' h
    rcases lt_trichotomy (d s) (d s') with h1 | h1 | h1
    · exact absurd h (hlt _ _ h1).ne
    · have : (e s : ℕ) = e s' := by simp only [r, h1] at h; omega
      exact e.injective (Fin.ext this)
    · exact absurd h (hlt _ _ h1).ne'
  · intro s
    rcases Nat.eq_zero_or_pos (d s) with h | h
    · have := hd0 s h; subst this; exact le_rfl
    · exact (hlt _ _ (by omega)).le
  · intro s hs
    obtain ⟨s', ⟨j, hj⟩, hlt'⟩ := hstep s hs
    refine ⟨j, ?_⟩
    rcases hj with rfl | rfl
    · exact Or.inl (hlt _ _ hlt')
    · exact Or.inr (hlt _ _ hlt')

end NikolovSegal.RelComm
