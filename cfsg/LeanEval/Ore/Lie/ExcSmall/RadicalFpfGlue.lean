module

public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfCore
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfLead
public import CFSG.LieType.Chevalley.ParabolicRadicalLevi

/-!
# Fixed-point-freeness from a root-product normal form

If every element of a subgroup `Q` is a product of distinct root elements `pinnedX α c`, with `α`
of level `ε * parabolicDegree ∈ [1, m]`, then `c = z * b` is fixed-point-free on `Q`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall.Fpf

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

theorem single_mem_graded (J : Set (Fin τ.rank)) (i : Label τ) :
    (Finsupp.single i 1 : RootModule τ K) ∈
      parabolicGraded τ K J (parabolicDegree τ J (labelWt τ i)) := by
  rw [parabolicGraded_eq_supported]
  exact Finsupp.single_mem_supported K 1 rfl

theorem fpf_of_rep (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (J : Set (Fin τ.rank)) (m : ℕ)
    (S : Set (Fin τ.rank → ℤ))
    (hS : ∀ α ∈ S, IsRoot τ α ∧ 1 ≤ ε * parabolicDegree τ J α ∧
      ε * parabolicDegree τ J α ≤ m)
    (Q : Subgroup (ModGL τ K))
    (hrep : ∀ y ∈ Q, ∃ L : List ((Fin τ.rank → ℤ) × K), (L.map Prod.fst).Nodup ∧
      (∀ p ∈ L, p.1 ∈ S) ∧ y = (L.map fun p => pinnedX τ K p.1 p.2).prod)
    (z b : ModGL τ K) (lam : Kˣ)
    (hz : ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
      (z : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x)
    (hb : b ∈ parabolicLevi τ K J)
    (hbu : ∃ N : ℕ, ((b : Module.End K (RootModule τ K)) - 1) ^ N = 0)
    (hlam : ∀ k : ℕ, 0 < k → k ≤ m → lam ^ k ≠ 1) :
    ∀ y ∈ Q, (z * b) * y = y * (z * b) → y = 1 := by
  intro y hy hcomm
  obtain ⟨L, hnd, hLS, rfl⟩ := hrep y hy
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  by_cases hne : ∃ p ∈ L, p.2 ≠ 0
  swap
  · push Not at hne
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [hne p hp, pinnedX_zero]
  exfalso
  have hρ : ∀ u v : Fin τ.rank → ℤ, (fun w => ε * parabolicDegree τ J w) (u + v) =
      (fun w => ε * parabolicDegree τ J w) u + (fun w => ε * parabolicDegree τ J w) v :=
    fun u v => by simp only [parabolicDegree_add, mul_add]
  obtain ⟨a, b', h, h1, hm, hφ, hne0⟩ := lead (K := K) (fun w => ε * parabolicDegree τ J w) hρ
    (m : ℤ) L hnd (fun p hp => ⟨(hS _ (hLS p hp)).1, (hS _ (hLS p hp)).2.1,
      (hS _ (hLS p hp)).2.2⟩) hne
  set Y : Module.End K (RootModule τ K) :=
    (((L.map fun p => pinnedX τ K p.1 p.2).prod : ModGL τ K) : Module.End K (RootModule τ K))
    with hY
  have hYe : Y = (L.map fun p => (pinnedX τ K p.1 p.2 : Module.End K (RootModule τ K))).prod := by
    rw [hY]
    exact map_list_prod (Units.coeHom (Module.End K (RootModule τ K))) _ |>.trans (by
      rw [List.map_map]; rfl)
  rw [← hYe] at hne0
  set c : Module.End K (RootModule τ K) := ((z * b : ModGL τ K) : Module.End K (RootModule τ K))
  have hc : Commute c Y := by
    have := congrArg (fun u : ModGL τ K => (u : Module.End K (RootModule τ K))) hcomm
    exact this
  have hcn : (c) * (Y - 1) = (Y - 1) * c := (hc.sub_right (Commute.one_right c)).eq
  -- apply the graded core
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ h by omega)
  have hh : (((lam ^ ε) ^ (k : ℤ) : Kˣ) : K) ≠ 1 := by
    intro h'
    have h'' : (lam ^ ε) ^ (k : ℤ) = 1 := Units.val_eq_one.1 h'
    rw [zpow_natCast] at h''
    have hk := hlam k (by omega) (by omega)
    rcases hε with rfl | rfl
    · exact hk (by simpa using h'')
    · rw [zpow_neg_one, inv_pow, inv_eq_one] at h''
      exact hk h''
  have hz' : ∀ i, (z : Module.End K (RootModule τ K)) (Finsupp.single i 1) =
      (((lam ^ ε) ^ (ε * parabolicDegree τ J (labelWt τ i)) : Kˣ) : K) • Finsupp.single i 1 := by
    intro i
    rw [← zpow_mul, ← mul_assoc, hεε, one_mul]
    exact hz _ _ (single_mem_graded J i)
  have hb' : ∀ i, (b : Module.End K (RootModule τ K)) (Finsupp.single i 1) ∈
      Finsupp.supported K K {a | ε * parabolicDegree τ J (labelWt τ a) =
        ε * parabolicDegree τ J (labelWt τ i)} := by
    intro i
    have h1 := parabolicLevi_preserves hb _ (single_mem_graded (K := K) J i)
    rw [parabolicGraded_eq_supported] at h1
    refine Finsupp.supported_mono (fun a ha => ?_) h1
    simp only [gradedLabels, Set.mem_ofPred_eq] at ha
    simp only [Set.mem_setOf_eq, ha]
  have hcomm' : ((z : Module.End K (RootModule τ K)) * (b : Module.End K (RootModule τ K))) *
      (Y - 1) = (Y - 1) * ((z : Module.End K (RootModule τ K)) *
        (b : Module.End K (RootModule τ K))) := by
    rw [← Units.val_mul]; exact hcn
  have := core_vanish (fun i => ε * parabolicDegree τ J (labelWt τ i))
    (z : Module.End K (RootModule τ K)) (b : Module.End K (RootModule τ K)) (Y - 1) (lam ^ ε)
    hz' hb' hbu hcomm' k hh b' a hφ
  exact hne0 this

end CFSG.LeanEval.Ore.ExcSmall.Fpf
