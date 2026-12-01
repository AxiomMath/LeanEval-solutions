module

public import CFSG.LieType.Chevalley.ParabolicRadicalLevi
public import CFSG.LieType.Chevalley.ParabolicGradedAction
public import CFSG.LieType.Chevalley.GraphFixedOrbitCollection
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGlue
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfOpp

/-!
# Fixed-point-freeness on the unipotent radical of a parabolic

`c = z * b` with `z` acting on the graded piece `parabolicGraded J d` by the scalar `λ ^ d`
and `b ∈ parabolicLevi J` unipotent.  If `λ ^ k ≠ 1` for `1 ≤ k ≤ m` (`m` = maximal level of a
radical root), then `c` centralises no non-trivial element of the radical, nor of the opposite
radical.  Proof idea: for `y` in the radical, `y - 1` raises the filtration
(`parabolicRadical_unipotent`); let `A` be the lowest-shift homogeneous component (shift `k`);
`c y = y c` gives `A ∘ b = λ ^ k • (b ∘ A)` on graded pieces, and `X ↦ b X b⁻¹` is unipotent, so
`A = 0` unless `λ ^ k = 1`.  (The shift `k` of the leading term must be shown to be `≤ m`, e.g. via
`parabolicRadicalGe` layers; if only `k ≤ 2 m` is reachable, prove the `2 * m` version and report.)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- The opposite radical: root subgroups for the negatives of the radical roots. -/
@[expose] def oppRadical (τ : Tag) (K : Type) [Field K] (J : Set (Fin τ.rank)) :
    Subgroup (ModGL τ K) :=
  rootSpan τ K {α | IsRoot τ α ∧ -α ∈ parabolicRadicalRoots τ J}

/-- `c = z * b` is fixed-point-free on the radical. -/
theorem radical_fpf (J : Set (Fin τ.rank)) (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, parabolicDegree τ J α ≤ m)
    (z b : ModGL τ K) (lam : Kˣ)
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (z : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
    (hb : b ∈ parabolicLevi τ K J)
    (hbu : ∃ N : ℕ, ((b : Module.End K (RootModule τ K)) - 1) ^ N = 0)
    (hlam : ∀ k : ℕ, 0 < k → k ≤ m → lam ^ k ≠ 1) :
    ∀ y ∈ parabolicRadical τ K J, (z * b) * y = y * (z * b) → y = 1 := by
  refine Fpf.fpf_of_rep 1 (Or.inl rfl) J m (parabolicRadicalRoots τ J)
    (fun α hα => ⟨hα.1.1, by simpa using one_le_parabolicDegree_of_mem hα, by simpa using hm α hα⟩)
    _ ?_ z b lam hz hb hbu hlam
  intro y hy
  have hfin : (parabolicRadicalRoots τ J).Finite :=
    (finite_setOf_isRoot τ).subset (by intro _ hα; exact hα.1.1)
  obtain ⟨l, hl, hlm⟩ := exists_list_of_finite hfin
  obtain ⟨c, hc⟩ := exists_list_prod_pinnedX_eq K (by intro _ hα; exact hα.1)
    (by intro α hα β hβ a b ha hb hr; exact add_mem_parabolicRadicalRoots hα.1 hβ ha hb hr)
    hl (fun α => hlm α) hy
  refine ⟨l.map fun α => (α, c α), ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using hl
  · intro p hp
    obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hp
    exact (hlm α).1 hα
  · rw [← hc, List.map_map]; rfl

/-- Same on the opposite radical. -/
theorem oppRadical_fpf (J : Set (Fin τ.rank)) (m : ℕ)
    (hm : ∀ α ∈ parabolicRadicalRoots τ J, parabolicDegree τ J α ≤ m)
    (z b : ModGL τ K) (lam : Kˣ)
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (z : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
    (hb : b ∈ parabolicLevi τ K J)
    (hbu : ∃ N : ℕ, ((b : Module.End K (RootModule τ K)) - 1) ^ N = 0)
    (hlam : ∀ k : ℕ, 0 < k → k ≤ m → lam ^ k ≠ 1) :
    ∀ y ∈ oppRadical τ K J, (z * b) * y = y * (z * b) → y = 1 := by
  refine Fpf.fpf_of_rep (-1) (Or.inr rfl) J m (Fpf.oppRoots τ J) (fun α hα => ?_)
    (oppRadical τ K J) (fun y hy => Fpf.opp_rep J y hy) z b lam hz hb hbu hlam
  have h1 := one_le_parabolicDegree_of_mem hα.2
  have h2 := hm _ hα.2
  rw [parabolicDegree_neg] at h1 h2
  exact ⟨hα.1, by linarith, by linarith⟩

/-- The Levi normalises the opposite radical. -/
theorem parabolicLevi_le_normalizer_oppRadical (J : Set (Fin τ.rank)) :
    parabolicLevi τ K J ≤ Subgroup.normalizer (oppRadical τ K J : Set (ModGL τ K)) :=
  Fpf.levi_le_normalizer_opp J

end CFSG.LeanEval.Ore.ExcSmall
