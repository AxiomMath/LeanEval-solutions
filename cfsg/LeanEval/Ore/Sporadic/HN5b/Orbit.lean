module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# A finite orbit given by tables

`G` acts on `V`, `G = ⟨a, b⟩`.  If `key : ℕ → V` is injective on `[0, n)` and the tables `α, β` satisfy
`a • key i = key (α i)`, `b • key i = key (β i)` with `α, β` bijections of `[0, n)`, then the set
`{key i}` is `G`-stable and `Fin n` becomes a `G`-set (`g • i` = the index of `g • key i`), on which `a, b` act by
`α, β`.
-/

public section

namespace HN5b

variable {G V : Type*} [Group G] [MulAction G V]

structure OrbitData (a b : G) (n : ℕ) where
  key : ℕ → V
  α : ℕ → ℕ
  β : ℕ → ℕ
  α_lt : ∀ i, i < n → α i < n
  β_lt : ∀ i, i < n → β i < n
  α_inj : ∀ i, i < n → ∀ j, j < n → α i = α j → i = j
  β_inj : ∀ i, i < n → ∀ j, j < n → β i = β j → i = j
  key_α : ∀ i, i < n → a • key i = key (α i)
  key_β : ∀ i, i < n → b • key i = key (β i)
  key_inj : ∀ i, i < n → ∀ j, j < n → key i = key j → i = j

variable {a b : G} {n : ℕ} (D : OrbitData (V := V) a b n)

/-- `α` is onto `[0, n)` (finite injective self-map) -/
theorem OrbitData.α_surj (j : ℕ) (hj : j < n) : ∃ i, i < n ∧ D.α i = j := by
  have hinj : Function.Injective (fun i : Fin n => (⟨D.α i, D.α_lt i i.2⟩ : Fin n)) := by
    intro i j h
    exact Fin.ext (D.α_inj i i.2 j j.2 (congrArg Fin.val h))
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨j, hj⟩
  exact ⟨i, i.2, congrArg Fin.val hi⟩

theorem OrbitData.β_surj (j : ℕ) (hj : j < n) : ∃ i, i < n ∧ D.β i = j := by
  have hinj : Function.Injective (fun i : Fin n => (⟨D.β i, D.β_lt i i.2⟩ : Fin n)) := by
    intro i j h
    exact Fin.ext (D.β_inj i i.2 j j.2 (congrArg Fin.val h))
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨j, hj⟩
  exact ⟨i, i.2, congrArg Fin.val hi⟩

/-- the key set is stable under the whole group, forwards and backwards -/
theorem OrbitData.closed' (hG : Subgroup.closure ({a, b} : Set G) = ⊤) (g : G) :
    (∀ i, i < n → ∃ j, j < n ∧ D.key j = g • D.key i) ∧
      (∀ i, i < n → ∃ j, j < n ∧ g • D.key j = D.key i) := by
  have hg : g ∈ Subgroup.closure ({a, b} : Set G) := by rw [hG]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨fun i hi => ⟨D.α i, D.α_lt i hi, (D.key_α i hi).symm⟩, fun i hi => ?_⟩
      obtain ⟨j, hj, e⟩ := D.α_surj i hi
      exact ⟨j, hj, by rw [D.key_α j hj, e]⟩
    · refine ⟨fun i hi => ⟨D.β i, D.β_lt i hi, (D.key_β i hi).symm⟩, fun i hi => ?_⟩
      obtain ⟨j, hj, e⟩ := D.β_surj i hi
      exact ⟨j, hj, by rw [D.key_β j hj, e]⟩
  | one => exact ⟨fun i hi => ⟨i, hi, (one_smul G _).symm⟩, fun i hi => ⟨i, hi, one_smul G _⟩⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨j, hj, e⟩ := hy.1 i hi
      obtain ⟨l, hl, e'⟩ := hx.1 j hj
      exact ⟨l, hl, by rw [mul_smul, ← e, e']⟩
    · obtain ⟨j, hj, e⟩ := hx.2 i hi
      obtain ⟨l, hl, e'⟩ := hy.2 j hj
      exact ⟨l, hl, by rw [mul_smul, e', e]⟩
  | inv x _ ihx =>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨j, hj, e⟩ := ihx.2 i hi
      exact ⟨j, hj, by rw [← e, inv_smul_smul]⟩
    · obtain ⟨j, hj, e⟩ := ihx.1 i hi
      exact ⟨j, hj, by rw [e, inv_smul_smul]⟩

/-- the action on indices -/
@[expose] noncomputable def OrbitData.act (hG : Subgroup.closure ({a, b} : Set G) = ⊤) (g : G) (i : Fin n) : Fin n :=
  ⟨Classical.choose ((D.closed' hG g).1 i i.2), (Classical.choose_spec ((D.closed' hG g).1 i i.2)).1⟩

theorem OrbitData.key_act (hG : Subgroup.closure ({a, b} : Set G) = ⊤) (g : G) (i : Fin n) :
    D.key (D.act hG g i) = g • D.key i :=
  (Classical.choose_spec ((D.closed' hG g).1 i i.2)).2

/-- the `G`-set structure on `Fin n` -/
@[expose] noncomputable def OrbitData.mulAction (hG : Subgroup.closure ({a, b} : Set G) = ⊤) : MulAction G (Fin n) where
  smul := D.act hG
  one_smul i := by
    apply Fin.ext
    have h := (D.key_act hG 1 i).trans (one_smul G (D.key i))
    exact D.key_inj _ (D.act hG 1 i).2 _ i.2 h
  mul_smul g h i := by
    apply Fin.ext
    have h1 := D.key_act hG (g * h) i
    have h2 := D.key_act hG g (D.act hG h i)
    have h3 := D.key_act hG h i
    exact D.key_inj _ (D.act hG (g * h) i).2 _ (D.act hG g (D.act hG h i)).2
      (h1.trans ((mul_smul g h _).trans ((congrArg (g • ·) h3.symm).trans h2.symm)))


theorem OrbitData.act_a (hG : Subgroup.closure ({a, b} : Set G) = ⊤) (i : Fin n) :
    ((D.act hG a i : Fin n) : ℕ) = D.α i :=
  D.key_inj _ (D.act hG a i).2 _ (D.α_lt i i.2) ((D.key_act hG a i).trans (D.key_α i i.2))

theorem OrbitData.act_b (hG : Subgroup.closure ({a, b} : Set G) = ⊤) (i : Fin n) :
    ((D.act hG b i : Fin n) : ℕ) = D.β i :=
  D.key_inj _ (D.act hG b i).2 _ (D.β_lt i i.2) ((D.key_act hG b i).trans (D.key_β i i.2))

/-- transitivity from reachability of every key from `key 0` -/
theorem OrbitData.exists_act_zero (hG : Subgroup.closure ({a, b} : Set G) = ⊤) (hn : 0 < n)
    (reach : ∀ i, i < n → ∃ g : G, g • D.key 0 = D.key i) (i : Fin n) :
    ∃ g : G, D.act hG g ⟨0, hn⟩ = i := by
  obtain ⟨g, hg⟩ := reach i i.2
  refine ⟨g, Fin.ext (D.key_inj _ (D.act hG g ⟨0, hn⟩).2 _ i.2 ?_)⟩
  exact (D.key_act hG g ⟨0, hn⟩).trans hg

theorem OrbitData.act_zero_iff (hG : Subgroup.closure ({a, b} : Set G) = ⊤) (hn : 0 < n) (g : G) :
    D.act hG g ⟨0, hn⟩ = ⟨0, hn⟩ ↔ g • D.key 0 = D.key 0 := by
  constructor
  · intro h
    have := D.key_act hG g ⟨0, hn⟩
    rw [h] at this
    exact this.symm
  · intro h
    exact Fin.ext (D.key_inj _ (D.act hG g ⟨0, hn⟩).2 _ hn ((D.key_act hG g ⟨0, hn⟩).trans h))

end HN5b
