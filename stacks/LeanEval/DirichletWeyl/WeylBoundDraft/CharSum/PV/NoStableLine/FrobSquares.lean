module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Algebra.Group.Even

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Squares in a topologically cyclic compact group

If `G` is a compact Hausdorff topological group with a dense cyclic subgroup `⟨Φ⟩` (e.g.
`π₁(Spec 𝔽_q) ≅ Ẑ`), then `G` is commutative and every element is `s²` or `Φ s²`.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum.NoStableLine

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- A group with a dense cyclic subgroup is commutative. -/
theorem comm_of_dense_zpowers (Φ : G) (hd : Dense (Subgroup.zpowers Φ : Set G)) (a b : G) :
    a * b = b * a := by
  have h1 : ∀ b ∈ (Subgroup.zpowers Φ : Set G), ∀ a : G, a * b = b * a := by
    intro b hb a
    have hcl : IsClosed {a : G | a * b = b * a} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    have : (Subgroup.zpowers Φ : Set G) ⊆ {a : G | a * b = b * a} := by
      rintro _ ⟨m, rfl⟩
      obtain ⟨n, rfl⟩ := hb
      exact (((Commute.refl Φ).zpow_zpow m n).eq)
    have := closure_minimal this hcl
    rw [hd.closure_eq] at this
    exact this (Set.mem_univ a)
  have hcl : IsClosed {b : G | a * b = b * a} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have : (Subgroup.zpowers Φ : Set G) ⊆ {b : G | a * b = b * a} := fun b hb => h1 b hb a
  have := closure_minimal this hcl
  rw [hd.closure_eq] at this
  exact this (Set.mem_univ b)

variable [CompactSpace G]

/-- The squares of a compact commutative group form a closed subgroup. -/
def sqSubgroup (hc : ∀ a b : G, a * b = b * a) : Subgroup G where
  carrier := Set.range fun s : G => s * s
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    refine ⟨s * t, ?_⟩
    show s * t * (s * t) = s * s * (t * t)
    calc s * t * (s * t) = s * (t * s) * t := by simp only [mul_assoc]
      _ = s * (s * t) * t := by rw [hc t s]
      _ = s * s * (t * t) := by simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s⁻¹, by simp [mul_inv_rev]⟩

theorem isClosed_sqSubgroup (hc : ∀ a b : G, a * b = b * a) :
    IsClosed (sqSubgroup hc : Set G) :=
  (isCompact_range (continuous_id.mul continuous_id)).isClosed

/-- Every element of a compact group with dense `⟨Φ⟩` is a square or `Φ` times a square. -/
theorem exists_sq_or_mul_sq (Φ : G) (hd : Dense (Subgroup.zpowers Φ : Set G)) (g : G) :
    ∃ s : G, g = s * s ∨ g = Φ * (s * s) := by
  have hc := comm_of_dense_zpowers Φ hd
  have hcl : IsClosed (Set.range (fun s : G => s * s) ∪ (Φ * ·) '' Set.range (fun s : G => s *
      s)) :=
    (isCompact_range (continuous_id.mul continuous_id)).isClosed.union
      ((isCompact_range (continuous_id.mul continuous_id)).image
        (continuous_const.mul continuous_id)).isClosed
  have hsub : (Subgroup.zpowers Φ : Set G) ⊆
      Set.range (fun s : G => s * s) ∪ (Φ * ·) '' Set.range (fun s : G => s * s) := by
    rintro _ ⟨m, rfl⟩
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
    · left; exact ⟨Φ ^ j, by simp only [← zpow_add]; congr 1; ring⟩
    · right; exact ⟨_, ⟨Φ ^ j, rfl⟩, by simp only [← zpow_add, ← zpow_one_add]; congr 1; ring⟩
  have := closure_minimal hsub hcl
  rw [hd.closure_eq] at this
  rcases this (Set.mem_univ g) with ⟨s, hs⟩ | ⟨_, ⟨s, rfl⟩, hs⟩
  · exact ⟨s, Or.inl hs.symm⟩
  · exact ⟨s, Or.inr hs.symm⟩

end DirichletWeylBound.CharSum.NoStableLine
