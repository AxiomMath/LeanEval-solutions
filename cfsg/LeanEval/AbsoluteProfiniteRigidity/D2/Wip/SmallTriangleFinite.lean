module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Triangle235

@[expose] public section

namespace Submission.SmallTriangleFinite

universe u

def normalSet {G : Type u} [Group G] {n : ℕ}
    (representative : Fin n → G) (r : G) : Set G :=
  Set.range fun q : Subgroup.zpowers r × Fin n ↦
    (q.1 : G) * representative q.2

lemma normalSet_finite {G : Type u} [Group G] {n : ℕ}
    (representative : Fin n → G) {r : G} (hr : r ^ 3 = 1) :
    (normalSet representative r).Finite := by
  have hrfin : IsOfFinOrder r := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨3, by norm_num, hr⟩
  letI : Finite (Subgroup.zpowers r) := finite_zpowers.mpr hrfin
  exact Set.finite_range _

lemma normalSet_mul_of_transition
    {G : Type u} [Group G] {n : ℕ}
    {representative : Fin n → G} {r g x : G}
    (htransition : ∀ i : Fin n, ∃ b : Subgroup.zpowers r, ∃ j : Fin n,
      representative i * g = (b : G) * representative j)
    (hx : x ∈ normalSet representative r) :
    x * g ∈ normalSet representative r := by
  obtain ⟨⟨a, i⟩, rfl⟩ := hx
  obtain ⟨b, j, hij⟩ := htransition i
  refine ⟨(a * b, j), ?_⟩
  change ((a : G) * (b : G)) * representative j =
    ((a : G) * representative i) * g
  calc
    (a : G) * (b : G) * representative j =
        (a : G) * ((b : G) * representative j) := by group
    _ = (a : G) * (representative i * g) := by rw [hij]
    _ = ((a : G) * representative i) * g := by group

lemma inv_eq_pow_two_of_cube_eq_one
    {G : Type u} [Group G] {r : G} (hr : r ^ 3 = 1) :
    r⁻¹ = r ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_succ'] using hr

lemma closure_pair_le_normalSet
    {G : Type u} [Group G] {n : ℕ} [NeZero n]
    {representative : Fin n → G} {p r : G}
    (hone : representative 0 = 1)
    (hp : p ^ 2 = 1) (hr : r ^ 3 = 1)
    (hmulP : ∀ {x : G}, x ∈ normalSet representative r →
      x * p ∈ normalSet representative r)
    (hmulR : ∀ {x : G}, x ∈ normalSet representative r →
      x * r ∈ normalSet representative r) :
    (Subgroup.closure ({p, r} : Set G) : Set G) ⊆
      normalSet representative r := by
  have hpMul : p * p = 1 := by simpa only [pow_two] using hp
  have hpInv : p⁻¹ = p := inv_eq_of_mul_eq_one_right hpMul
  have hrInv : r⁻¹ = r ^ 2 := inv_eq_pow_two_of_cube_eq_one hr
  have honeMem : (1 : G) ∈ normalSet representative r := by
    refine ⟨(1, 0), ?_⟩
    simp [hone]
  intro x hx
  induction hx using Subgroup.closure_induction_right with
  | one => exact honeMem
  | mul_right x hx y hy hnormal =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hmulP hnormal
      · exact hmulR hnormal
  | mul_inv_cancel x hx y hy hnormal =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · rw [hpInv]
        exact hmulP hnormal
      · rw [hrInv]
        have h1 := hmulR hnormal
        have h2 := hmulR h1
        simpa only [pow_two, mul_assoc] using h2

lemma finite_of_normalSet
    {G : Type u} [Group G] {n : ℕ} [NeZero n]
    {representative : Fin n → G} {p r : G}
    (hone : representative 0 = 1)
    (hp : p ^ 2 = 1) (hr : r ^ 3 = 1)
    (hmulP : ∀ {x : G}, x ∈ normalSet representative r →
      x * p ∈ normalSet representative r)
    (hmulR : ∀ {x : G}, x ∈ normalSet representative r →
      x * r ∈ normalSet representative r)
    (hgen : Subgroup.closure ({p, r} : Set G) = ⊤) : Finite G := by
  rw [← Set.finite_univ_iff]
  apply (normalSet_finite representative hr).subset
  intro x hx
  apply closure_pair_le_normalSet hone hp hr hmulP hmulR
  rw [hgen]
  exact Subgroup.mem_top x

namespace Triangle232

def representative {G : Type u} [Group G] (p : G) : Fin 2 → G :=
  ![1, p]

lemma pr_eq_inv_mul_p {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 2 = 1) :
    p * r = r⁻¹ * p := by
  have hpMul : p * p = 1 := by simpa only [pow_two] using hp
  have hword : (p * r * p) * r = 1 := by
    simpa only [pow_two, mul_assoc] using hpr
  have hcore : p * r * p = r⁻¹ := eq_inv_of_mul_eq_one_left hword
  calc
    p * r = (p * r * p) * p := by
      simp only [mul_assoc, hpMul, mul_one]
    _ = r⁻¹ * p := by rw [hcore]

lemma representative_mul_p {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (i : Fin 2) :
    ∃ b : Subgroup.zpowers r, ∃ j : Fin 2,
      representative p i * p = (b : G) * representative p j := by
  let oneZ : Subgroup.zpowers r := 1
  have hpMul : p * p = 1 := by simpa only [pow_two] using hp
  fin_cases i
  · exact ⟨oneZ, 1, by simp [oneZ, representative]⟩
  · exact ⟨oneZ, 0, by simp [oneZ, representative, hpMul]⟩

lemma representative_mul_r {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 2 = 1) (i : Fin 2) :
    ∃ b : Subgroup.zpowers r, ∃ j : Fin 2,
      representative p i * r = (b : G) * representative p j := by
  let oneZ : Subgroup.zpowers r := 1
  let rZ : Subgroup.zpowers r := ⟨r, Subgroup.mem_zpowers r⟩
  let riZ : Subgroup.zpowers r := rZ⁻¹
  fin_cases i
  · exact ⟨rZ, 0, by simp [rZ, representative]⟩
  · refine ⟨riZ, 1, ?_⟩
    simpa [riZ, rZ, representative] using pr_eq_inv_mul_p hp hpr

theorem finite_of_pair_generates_of_orders_two_three_two
    {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 3 = 1)
    (hpr : (p * r) ^ 2 = 1)
    (hgen : Subgroup.closure ({p, r} : Set G) = ⊤) : Finite G := by
  apply finite_of_normalSet (representative := representative p)
    (by simp [representative]) hp hr
  · intro x hx
    exact normalSet_mul_of_transition (representative_mul_p hp) hx
  · intro x hx
    exact normalSet_mul_of_transition (representative_mul_r hp hpr) hx
  · exact hgen

end Triangle232

namespace Triangle233

def representative {G : Type u} [Group G] (p r : G) : Fin 4 → G :=
  ![1, p, p * r, p * r⁻¹]

lemma representative_mul_p {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 3 = 1) (i : Fin 4) :
    ∃ b : Subgroup.zpowers r, ∃ j : Fin 4,
      representative p r i * p = (b : G) * representative p r j := by
  let oneZ : Subgroup.zpowers r := 1
  let rZ : Subgroup.zpowers r := ⟨r, Subgroup.mem_zpowers r⟩
  let riZ : Subgroup.zpowers r := rZ⁻¹
  have hpMul : p * p = 1 := by simpa only [pow_two] using hp
  fin_cases i
  · exact ⟨oneZ, 1, by simp [oneZ, representative]⟩
  · exact ⟨oneZ, 0, by simp [oneZ, representative, hpMul]⟩
  · refine ⟨riZ, 3, ?_⟩
    simpa [riZ, rZ, representative, mul_assoc] using
      Submission.Triangle235.core_relation hp hpr
  · refine ⟨rZ, 2, ?_⟩
    simpa [rZ, representative, mul_assoc] using
      Submission.Triangle235.inv_core_relation hp hpr

lemma representative_mul_r {G : Type u} [Group G] {p r : G}
    (hr : r ^ 3 = 1) (i : Fin 4) :
    ∃ b : Subgroup.zpowers r, ∃ j : Fin 4,
      representative p r i * r = (b : G) * representative p r j := by
  let oneZ : Subgroup.zpowers r := 1
  let rZ : Subgroup.zpowers r := ⟨r, Subgroup.mem_zpowers r⟩
  have hrInv : r⁻¹ = r ^ 2 := inv_eq_pow_two_of_cube_eq_one hr
  fin_cases i
  · exact ⟨rZ, 0, by simp [rZ, representative]⟩
  · exact ⟨oneZ, 2, by simp [oneZ, representative]⟩
  · refine ⟨oneZ, 3, ?_⟩
    simp [oneZ, representative, hrInv, pow_two, mul_assoc]
  · exact ⟨oneZ, 1, by simp [oneZ, representative]⟩

theorem finite_of_pair_generates_of_orders_two_three_three
    {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 3 = 1)
    (hpr : (p * r) ^ 3 = 1)
    (hgen : Subgroup.closure ({p, r} : Set G) = ⊤) : Finite G := by
  apply finite_of_normalSet (representative := representative p r)
    (by simp [representative]) hp hr
  · intro x hx
    exact normalSet_mul_of_transition (representative_mul_p hp hpr) hx
  · intro x hx
    exact normalSet_mul_of_transition (representative_mul_r hr) hx
  · exact hgen

end Triangle233

end Submission.SmallTriangleFinite
