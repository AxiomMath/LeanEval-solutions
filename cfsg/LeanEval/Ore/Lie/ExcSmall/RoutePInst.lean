module

public import LeanEval.Ore.Lie.ExcSmall.RouteP
public import LeanEval.Ore.Lie.ExcSmall.LevelTorus

/-!
# Route P: per-type data (Levi `J`, type A, max level `m`, a good `λ`)

`J = S ∖ {j}` with `j` = node removed (0-indexed in the corpus `Tag.cartan` numbering; check it against
`cartanE`!). Intended: G2 remove either node (A1), F4 the node giving A1×A2 (m = 3),
E6/E7/E8 remove Bourbaki α2 (A5/A6/A7; m = 2/2/3); E6 removes α3 (A1×A4, m = 2). `exists_good_lam`: for `q ≥ 7` there is `μ` with
`λ = μ ^ D` (`D` from `exists_levelTorus`) of order `> m` (for E6, D=3: (q-1)/gcd(q-1,3) > 2 for q ≥ 7;
E7, D=2).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- The removed node. -/
@[expose] def routePNode : (τ : Tag) → Fin τ.rank
  | .G2 => ⟨0, by decide⟩
  | .F4 => ⟨1, by decide⟩
  | .D4 => ⟨0, by decide⟩
  | .E6 => ⟨2, by decide⟩
  | .E7 => ⟨1, by decide⟩
  | .E8 => ⟨1, by decide⟩

@[expose] def routePJ (τ : Tag) : Set (Fin τ.rank) := {i | i ≠ routePNode τ}

/-- Max level of a radical root. -/
@[expose] def routePm : Tag → ℕ
  | .G2 => 2 | .F4 => 3 | .D4 => 1 | .E6 => 2 | .E7 => 2 | .E8 => 3

theorem routePm_aux (τ : Tag) :
    ∀ α ∈ rootFinset τ, α (routePNode τ) ≤ (routePm τ : ℤ) := by
  intro α hα
  rw [rootFinset, List.mem_toFinset, List.mem_map] at hα
  obtain ⟨k, hk, rfl⟩ := hα
  rw [List.mem_range] at hk
  revert k
  cases τ <;> decide +kernel

theorem routePm_spec (τ : Tag) :
    ∀ α ∈ parabolicRadicalRoots τ (routePJ τ), parabolicDegree τ (routePJ τ) α ≤ routePm τ := by
  intro α hα
  have hroot : IsRoot τ α := hα.1.1
  have h := routePm_aux τ α (mem_rootFinset.2 hroot)
  have : parabolicDegree τ (routePJ τ) α = α (routePNode τ) := by
    classical
    unfold parabolicDegree routePJ
    rw [Finset.sum_eq_single (routePNode τ)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [this]; exact h

/-- Vector `e` and `D` with `∑ e_i C_ik = D δ_{k,node}`. -/
@[expose] def routePVec : (τ : Tag) → (Fin τ.rank → ℤ) × ℕ
  | .G2 => (![2, 1], 1)
  | .F4 => (![3, 6, 4, 2], 1)
  | .D4 => (![2, 1, 2, 1], 2)
  | .E6 => (![5, 6, 10, 12, 8, 4], 3)
  | .E7 => (![4, 7, 8, 12, 9, 6, 3], 2)
  | .E8 => (![5, 8, 10, 15, 12, 9, 6, 3], 1)

theorem routePVec_key (τ : Tag) : ∀ k : Fin τ.rank,
    ∑ i, (routePVec τ).1 i * τ.cartan i k = if k = routePNode τ then ((routePVec τ).2 : ℤ) else 0 := by
  cases τ <;> decide

theorem routePVec_bound (τ : Tag) :
    (routePVec τ).2 * routePm τ ≤ 4 ∨ (τ = .E6 ∧ (routePVec τ).2 * routePm τ = 6) := by
  cases τ <;> first | (left; decide) | (right; exact ⟨rfl, by decide⟩)

/-- Field sizes for which route P is available. -/
@[expose] def routePGood : Tag → ℕ → Prop
  | .G2, n => n = 5 ∨ 7 ≤ n
  | .F4, n => 5 ≤ n
  | .E6, n => 5 ≤ n ∧ n ≠ 7
  | .E7, n => 7 ≤ n
  | .E8, n => 5 ≤ n
  | .D4, _ => False

theorem routePGood.five {τ : Tag} {n : ℕ} (h : routePGood τ n) : 5 ≤ n := by
  cases τ <;> simp only [routePGood] at h <;> omega

theorem routePGood.ne_D4 {τ : Tag} {n : ℕ} (h : routePGood τ n) : τ ≠ .D4 := by
  rintro rfl; exact h

theorem routePGood_bound (τ : Tag) (n : ℕ) (h : routePGood τ n) (hτ : τ ≠ .E6) :
    (routePVec τ).2 * routePm τ < n - 1 := by
  cases τ <;> simp only [routePGood] at h <;>
    first | exact absurd rfl hτ | (simp [routePVec, routePm] <;> omega)

theorem routeE6_nat (n k : ℕ) (h5 : 5 ≤ n) (h7 : n ≠ 7) (hk : 0 < k) (hk2 : k ≤ 2)
    (h : n - 1 ∣ 3 * k) : False := by
  have := Nat.le_of_dvd (by omega) h
  have : n ≤ 7 := by omega
  interval_cases n <;> interval_cases k <;> omega

theorem exists_good_levelTorus (τ : Tag) {K : Type} [Field K] [Finite K]
    (hK : routePGood τ (Nat.card K)) :
    ∃ lam : Kˣ, (∀ k : ℕ, 0 < k → k ≤ routePm τ → lam ^ k ≠ 1) ∧ ∃ z ∈ torusGroup τ K,
      ∀ (d : ℤ) (x : RootModule τ K), x ∈ parabolicGraded τ K (routePJ τ) d →
        (z : Module.End K (RootModule τ K)) x = ((lam ^ d : Kˣ) : K) • x := by
  classical
  have hτ := hK.ne_D4
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨μ, hμ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf μ = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hμ, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units]
  refine ⟨μ ^ (routePVec τ).2, fun k hk hkm h => ?_, ?_⟩
  · rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord] at h
    by_cases h6 : τ = .E6
    · subst h6
      exact routeE6_nat _ k hK.1 hK.2 hk hkm h
    · have h1 := Nat.le_of_dvd (Nat.mul_pos (by cases τ <;> decide) hk) h
      have h2 : (routePVec τ).2 * k ≤ (routePVec τ).2 * routePm τ := Nat.mul_le_mul_left _ hkm
      have := routePGood_bound τ _ hK h6
      omega
  · refine levelTorus_of_vec (routePJ τ) (routePVec τ).2 (routePVec τ).1 (fun k => ?_) μ
    rw [routePVec_key]
    by_cases hk : k = routePNode τ <;> simp [routePJ, hk]

/-- Table: `routeSurjVec τ k` satisfies `∑ i, e i * C i j = δ_{jk}` for `j, k ≠ node`. -/
def routeSurjVec : (τ : Tag) → Fin τ.rank → Fin τ.rank → ℤ
  | .G2 => ![![0, 0], ![3, 2]]
  | .F4 => ![![2, 3, 2, 1], ![0, 0, 0, 0], ![4, 8, 6, 3], ![2, 4, 3, 2]]
  | .D4 => fun _ _ => 0
  | .E6 => ![![3, 3, 5, 6, 4, 2], ![1, 2, 2, 3, 2, 1], ![0, 0, 0, 0, 0, 0], ![2, 3, 4, 6, 4, 2],
      ![3, 4, 6, 8, 6, 3], ![-1, -1, -2, -2, -1, 0]]
  | .E7 => ![![2, 2, 3, 4, 3, 2, 1], ![0, 0, 0, 0, 0, 0, 0], ![3, 4, 6, 8, 6, 4, 2],
      ![4, 6, 8, 12, 9, 6, 3], ![1, 1, 2, 3, 3, 2, 1], ![2, 3, 4, 6, 5, 4, 2],
      ![-1, -2, -2, -3, -2, -1, 0]]
  | .E8 => ![![4, 5, 7, 10, 8, 6, 4, 2], ![0, 0, 0, 0, 0, 0, 0, 0],
      ![7, 10, 14, 20, 16, 12, 8, 4], ![10, 15, 20, 30, 24, 18, 12, 6],
      ![8, 12, 16, 24, 20, 15, 10, 5], ![6, 9, 12, 18, 15, 12, 8, 4],
      ![4, 6, 8, 12, 10, 8, 6, 3], ![2, 3, 4, 6, 5, 4, 3, 2]]

theorem routeSurjVec_key (τ : Tag) (hτ : τ ≠ .D4) : ∀ k j : Fin τ.rank,
    k ≠ routePNode τ → j ≠ routePNode τ →
      ∑ i, routeSurjVec τ k i * τ.cartan i j = if j = k then 1 else 0 := by
  cases τ <;> first | exact absurd rfl hτ | decide

theorem routeP_torus_surj (τ : Tag) (hτ : τ ≠ .D4) {K : Type} [Field K]
    (k : Fin τ.rank) (hk : k ∈ routePJ τ) (d : Kˣ) :
    ∃ t ∈ torusGroup τ K, ∀ i ∈ routePJ τ,
      (t : Module.End K (RootModule τ K)) (rootVec τ K (Pi.single i 1)) =
        ((d ^ (if i = k then (1 : ℤ) else 0) : Kˣ) : K) • rootVec τ K (Pi.single i 1) := by
  classical
  obtain ⟨z, hz, -, hr⟩ := torus_exp_act (τ := τ) (K := K) (routeSurjVec τ k) d
  refine ⟨z, hz, fun i hi => ?_⟩
  rw [hr (isRoot_single τ i)]
  have h1 : ∀ a, ∑ l, τ.cartan a l * (Pi.single i 1 : Fin τ.rank → ℤ) l = τ.cartan a i := by
    intro a
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  simp only [h1]
  rw [routeSurjVec_key τ hτ k i hk hi]

end CFSG.LeanEval.Ore.ExcSmall
