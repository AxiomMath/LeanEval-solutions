module

public import CFSG.LieType.Chevalley.ParabolicRootFactorData
public import CFSG.LieType.Chevalley.ParabolicGradedAction
public import CFSG.LieType.Chevalley.BorelStructure

/-!
# Central torus elements of a standard Levi acting by `λ ^ level`

For `J ⊆ simple roots` we need `z ∈ torusGroup` (product of `torusElt i t`, i.e. coroot images)
with `α(z) = λ ^ (parabolicDegree J α)` for every root `α` (`α_i(z) = 1` for `i ∈ J`,
`α_j(z) = λ` for `j ∉ J`).  Solving needs the inverse Cartan matrix, so `λ` is taken as
`μ ^ D` with `D` the determinant of the Cartan matrix (`D = 1` for G2, F4, E8; 3 for E6;
2 for E7; 4 for D4).  `z` then fixes the `hVec`s and scales root vectors of level `d` by `λ ^ d`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

/-- Product of `torusElt`s along a list acts diagonally. -/
theorem torus_list_act (l : List (Fin τ.rank × Kˣ)) :
    (l.map fun p => torusElt τ K p.1 p.2).prod ∈ torusGroup τ K ∧
    (∀ j, ((l.map fun p => torusElt τ K p.1 p.2).prod : Module.End K (RootModule τ K))
        (hVec τ K j) = hVec τ K j) ∧
    ∀ {α : Fin τ.rank → ℤ}, IsRoot τ α →
      ((l.map fun p => torusElt τ K p.1 p.2).prod : Module.End K (RootModule τ K))
        (rootVec τ K α) =
      (((l.map fun p => p.2 ^ (∑ j, τ.cartan p.1 j * α j)).prod : Kˣ) : K) • rootVec τ K α := by
  induction l with
  | nil =>
    refine ⟨one_mem _, fun j => by simp, fun {α} hα => by simp⟩
  | cons p l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, fun j => ?_, fun {α} hα => ?_⟩
    · simp only [List.map_cons, List.prod_cons]
      exact mul_mem (Subgroup.subset_closure ⟨p, rfl⟩) h1
    · simp only [List.map_cons, List.prod_cons, Units.val_mul, Module.End.mul_apply]
      rw [h2, torusElt_hVec]
    · simp only [List.map_cons, List.prod_cons, Units.val_mul, Module.End.mul_apply]
      rw [h3 hα, map_smul, torusElt_rootVec _ _ hα, smul_smul, mul_comm]

theorem prod_zpow_aux {G : Type*} [CommGroup G] (μ : G) {n : ℕ} (f : Fin n → ℤ) :
    μ ^ (∑ i, f i) = ∏ i, μ ^ f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, zpow_add, ih (fun i => f i.succ)]

theorem torus_exp_act (e : Fin τ.rank → ℤ) (μ : Kˣ) :
    ∃ z ∈ torusGroup τ K, (∀ j, (z : Module.End K (RootModule τ K)) (hVec τ K j) = hVec τ K j) ∧
      ∀ {α : Fin τ.rank → ℤ}, IsRoot τ α →
        (z : Module.End K (RootModule τ K)) (rootVec τ K α) =
          ((μ ^ (∑ i, e i * ∑ j, τ.cartan i j * α j) : Kˣ) : K) • rootVec τ K α := by
  obtain ⟨h1, h2, h3⟩ := torus_list_act (τ := τ) (K := K)
    ((List.finRange τ.rank).map fun i => (i, μ ^ e i))
  refine ⟨_, h1, h2, fun {α} hα => ?_⟩
  rw [h3 hα]
  congr 3
  simp only [List.map_map, Function.comp_def]
  rw [← Fin.prod_univ_def (fun i => (μ ^ e i) ^ (∑ j, τ.cartan i j * α j)), prod_zpow_aux]
  simp_rw [← zpow_mul]

/-- Inverse Cartan matrix up to the determinant. -/
theorem cartan_inv_int (τ : Tag) :
    ∃ D : ℕ, 0 < D ∧ ∃ E : Matrix (Fin τ.rank) (Fin τ.rank) ℤ,
      E * τ.cartan = (D : ℤ) • (1 : Matrix (Fin τ.rank) (Fin τ.rank) ℤ) ∧
      (τ = .G2 ∨ τ = .F4 ∨ τ = .E8 → D = 1) := by
  cases τ
  · exact ⟨1, by norm_num, !![2, 1; 3, 2], by decide, fun _ => rfl⟩
  · exact ⟨1, by norm_num, !![2, 3, 2, 1; 3, 6, 4, 2; 4, 8, 6, 3; 2, 4, 3, 2], by decide,
      fun _ => rfl⟩
  · exact ⟨4, by norm_num, !![4, 2, 4, 2; 2, 4, 4, 2; 4, 4, 8, 4; 2, 2, 4, 4], by decide,
      by simp⟩
  · exact ⟨3, by norm_num, !![4, 3, 5, 6, 4, 2; 3, 6, 6, 9, 6, 3; 5, 6, 10, 12, 8, 4;
      6, 9, 12, 18, 12, 6; 4, 6, 8, 12, 10, 5; 2, 3, 4, 6, 5, 4], by decide, by simp⟩
  · exact ⟨2, by norm_num, !![4, 4, 6, 8, 6, 4, 2; 4, 7, 8, 12, 9, 6, 3; 6, 8, 12, 16, 12, 8, 4;
      8, 12, 16, 24, 18, 12, 6; 6, 9, 12, 18, 15, 10, 5; 4, 6, 8, 12, 10, 8, 4;
      2, 3, 4, 6, 5, 4, 3], by decide, by simp⟩
  · exact ⟨1, by norm_num, !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3;
      7, 10, 14, 20, 16, 12, 8, 4; 10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5;
      6, 9, 12, 18, 15, 12, 8, 4; 4, 6, 8, 12, 10, 8, 6, 3; 2, 3, 4, 6, 5, 4, 3, 2], by decide,
      fun _ => rfl⟩

open Classical in
theorem levelTorus_of_vec (J : Set (Fin τ.rank)) (D : ℕ) (e : Fin τ.rank → ℤ)
    (key : ∀ k, ∑ i, e i * τ.cartan i k = if k ∈ J then 0 else (D : ℤ)) (μ : Kˣ) :
    ∃ z ∈ torusGroup τ K,
      ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
        (z : Module.End K (RootModule τ K)) x = (((μ ^ D) ^ d : Kˣ) : K) • x := by
  classical
  obtain ⟨z, hz, hh, hr⟩ := torus_exp_act (τ := τ) (K := K) e μ
  have hdeg : ∀ α : Fin τ.rank → ℤ, ∑ i, e i * ∑ j, τ.cartan i j * α j =
      D * parabolicDegree τ J α := by
    intro α
    simp only [Finset.mul_sum, parabolicDegree]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := key j
    calc ∑ i, e i * (τ.cartan i j * α j) = (∑ i, e i * τ.cartan i j) * α j := by
          rw [Finset.sum_mul]; simp [mul_assoc]
      _ = _ := by rw [this]; split_ifs <;> simp
  refine ⟨z, hz, fun d x hx => ?_⟩
  unfold parabolicGraded at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨α, hα, hd, rfl⟩ | ⟨rfl, i, rfl⟩
    · rw [hr hα, hdeg, hd, mul_comm, ← zpow_natCast, ← zpow_mul, mul_comm]
    · simp [hh]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

theorem levelTorus_aux (J : Set (Fin τ.rank)) (D : ℕ) (E : Matrix (Fin τ.rank) (Fin τ.rank) ℤ)
    (hE : E * τ.cartan = (D : ℤ) • (1 : Matrix (Fin τ.rank) (Fin τ.rank) ℤ)) (μ : Kˣ) :
    ∃ z ∈ torusGroup τ K,
      ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
        (z : Module.End K (RootModule τ K)) x = (((μ ^ D) ^ d : Kˣ) : K) • x := by
  classical
  let e : Fin τ.rank → ℤ := fun i => ∑ j, if j ∈ J then 0 else E j i
  refine levelTorus_of_vec J D e ?_ μ
  have key : ∀ k, ∑ i, e i * τ.cartan i k = if k ∈ J then 0 else (D : ℤ) := by
    intro k
    have h : ∀ j, ∑ i, E j i * τ.cartan i k = (D : ℤ) * if j = k then 1 else 0 := by
      intro j
      have h0 := congrFun (congrFun hE j) k
      rw [Matrix.mul_apply] at h0
      rw [h0]
      simp [Matrix.one_apply]
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, (if j ∈ J then 0 else E j i) * τ.cartan i k =
        if j ∈ J then 0 else (D : ℤ) * if j = k then 1 else 0 := by
      intro j
      by_cases hj : j ∈ J
      · simp [hj]
      · rw [if_neg hj]; simp only [hj, if_false]; exact h j
    simp only [this]
    by_cases hk : k ∈ J
    · rw [if_pos hk]
      exact Finset.sum_eq_zero fun x _ => by
        split_ifs with h1 h2 <;> first | rfl | (subst h2; exact absurd hk h1)
    · rw [if_neg hk, Finset.sum_eq_single k]
      · simp [hk]
      · intro x _ hx; simp [hx]
      · simp
  exact key

theorem exists_levelTorus (J : Set (Fin τ.rank)) :
    ∃ D : ℕ, 0 < D ∧ ∀ μ : Kˣ, ∃ z ∈ torusGroup τ K,
      ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
        (z : Module.End K (RootModule τ K)) x = (((μ ^ D) ^ d : Kˣ) : K) • x := by
  obtain ⟨D, hD, E, hE, -⟩ := cartan_inv_int τ
  exact ⟨D, hD, fun μ => levelTorus_aux J D E hE μ⟩

/-- For `G2`, `F4`, `E8` (unimodular Cartan matrix) one may take `D = 1`. -/
theorem exists_levelTorus_unimodular (J : Set (Fin τ.rank))
    (hτ : τ = .G2 ∨ τ = .F4 ∨ τ = .E8) (lam : Kˣ) :
    ∃ z ∈ torusGroup τ K,
      ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K J d →
        (z : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x := by
  obtain ⟨D, hD, E, hE, h1⟩ := cartan_inv_int τ
  obtain rfl := h1 hτ
  simpa using levelTorus_aux J 1 E hE lam

end CFSG.LeanEval.Ore.ExcSmall
