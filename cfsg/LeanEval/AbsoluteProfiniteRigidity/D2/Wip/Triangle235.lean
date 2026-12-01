module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps

@[expose] public section

namespace Submission.Triangle235

universe u

lemma core_relation {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 3 = 1) :
    p * r * p = r⁻¹ * p * r⁻¹ := by
  have hp' : p * p = 1 := by simpa [pow_two] using hp
  have hpr' : p * r * p * r * p * r = 1 := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hpr
  have hpr'' : (p * r * p) * (r * p * r) = 1 := by
    simpa only [mul_assoc] using hpr'
  have hp_inv : p⁻¹ = p := inv_eq_of_mul_eq_one_right hp'
  calc
    p * r * p = (r * p * r)⁻¹ := eq_inv_of_mul_eq_one_left hpr''
    _ = r⁻¹ * p⁻¹ * r⁻¹ := by group
    _ = r⁻¹ * p * r⁻¹ := by rw [hp_inv]

lemma inv_core_relation {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 3 = 1) :
    p * r⁻¹ * p = r * p * r := by
  have hp_mul : p * p = 1 := by simpa [pow_two] using hp
  have hp_inv : p⁻¹ = p := inv_eq_of_mul_eq_one_right hp_mul
  have h := congrArg Inv.inv (core_relation hp hpr)
  simpa only [mul_inv_rev, inv_inv, hp_inv, mul_assoc] using h

lemma inv_eq_pow_four {G : Type u} [Group G] {r : G}
    (hr : r ^ 5 = 1) : r⁻¹ = r ^ 4 := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_succ'] using hr

lemma cube_eq_inv_sq {G : Type u} [Group G] {r : G}
    (hr : r ^ 5 = 1) : r ^ 3 = (r⁻¹) ^ 2 := by
  have h : r ^ 3 * r ^ 2 = 1 := by
    rw [← pow_add]
    norm_num
    exact hr
  calc
    r ^ 3 = (r ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left h
    _ = (r⁻¹) ^ 2 := by group

lemma core_tail {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 3 = 1) :
    r⁻¹ * p = p * r * p * r := by
  calc
    r⁻¹ * p = (r⁻¹ * p * r⁻¹) * r := by group
    _ = (p * r * p) * r := by rw [core_relation hp hpr]

lemma inverse_core_middle {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 3 = 1) :
    r * p * r = p * r⁻¹ * p := by
  exact (inv_core_relation hp hpr).symm

lemma bridge_eight {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) :
    p * r ^ 2 * p * r⁻¹ * p = p * (r⁻¹) ^ 2 * p * r := by
  have hp_mul : p * p = 1 := by simpa [pow_two] using hp
  have hcollapse : p * (p * r * p * r) = r * p * r := by
    calc
      p * (p * r * p * r) = (p * p) * r * p * r := by group
      _ = r * p * r := by rw [hp_mul]; simp
  calc
    p * r ^ 2 * p * r⁻¹ * p =
        p * r ^ 2 * p * (r⁻¹ * p) := by group
    _ = p * r ^ 2 * p * (p * r * p * r) := by
      rw [core_tail hp hpr]
    _ = p * r ^ 2 * (p * (p * r * p * r)) := by group
    _ = p * r ^ 2 * (r * p * r) := by rw [hcollapse]
    _ = p * (r ^ 2 * r) * p * r := by group
    _ = p * r ^ 3 * p * r := by rw [← pow_succ]
    _ = p * (r⁻¹) ^ 2 * p * r := by rw [cube_eq_inv_sq hr]

lemma bridge_six {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 3 = 1) :
    p * r ^ 2 * p * r = r⁻¹ * p * (r⁻¹) ^ 2 * p := by
  calc
    p * r ^ 2 * p * r = p * r * (r * p * r) := by
      simp only [pow_two, mul_assoc]
    _ = p * r * (p * r⁻¹ * p) := by
      rw [inverse_core_middle hp hpr]
    _ = (p * r * p) * r⁻¹ * p := by group
    _ = (r⁻¹ * p * r⁻¹) * r⁻¹ * p := by
      rw [core_relation hp hpr]
    _ = r⁻¹ * p * (r⁻¹) ^ 2 * p := by
      simp only [pow_two, mul_assoc]

lemma conjugated_core_tail {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 3 = 1) :
    r⁻¹ * p * r = p * r * p * r ^ 2 := by
  calc
    r⁻¹ * p * r = (r⁻¹ * p * r⁻¹) * r ^ 2 := by
      simp only [pow_two, mul_assoc]
      group
    _ = (p * r * p) * r ^ 2 := by rw [core_relation hp hpr]

lemma bridge_nine {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) :
    p * (r⁻¹) ^ 2 * p * r * r =
      r * (p * r ^ 2 * p * (r⁻¹) ^ 2) := by
  calc
    p * (r⁻¹) ^ 2 * p * r * r =
        p * r⁻¹ * (r⁻¹ * p * r) * r := by
      simp only [pow_two, mul_assoc]
    _ = p * r⁻¹ * (p * r * p * r ^ 2) * r := by
      rw [conjugated_core_tail hp hpr]
    _ = (p * r⁻¹ * p) * r * p * (r ^ 2 * r) := by group
    _ = (p * r⁻¹ * p) * r * p * r ^ 3 := by rw [← pow_succ]
    _ = (r * p * r) * r * p * r ^ 3 := by
      rw [inv_core_relation hp hpr]
    _ = r * (p * r ^ 2 * p * r ^ 3) := by
      simp only [pow_two, mul_assoc]
    _ = r * (p * r ^ 2 * p * (r⁻¹) ^ 2) := by
      rw [cube_eq_inv_sq hr]

lemma pr_rewrite {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hpr : (p * r) ^ 3 = 1) :
    p * r = r⁻¹ * p * r⁻¹ * p := by
  have hp_mul : p * p = 1 := by simpa [pow_two] using hp
  calc
    p * r = (p * r * p) * p := by
      simp only [mul_assoc, hp_mul, mul_one]
    _ = (r⁻¹ * p * r⁻¹) * p := by rw [core_relation hp hpr]

lemma bridge_eleven {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) :
    p * r ^ 2 * p * (r⁻¹) ^ 2 * p * r =
      r⁻¹ * (p * r ^ 2 * p * (r⁻¹) ^ 2 * p) := by
  have h8 := bridge_eight hp hr hpr
  have h9 := bridge_nine hp hr hpr
  have h10ri :
      (p * r ^ 2 * p * (r⁻¹) ^ 2) * r⁻¹ =
        r⁻¹ * (p * (r⁻¹) ^ 2 * p * r) := by
    apply mul_right_cancel (b := r)
    calc
      ((p * r ^ 2 * p * (r⁻¹) ^ 2) * r⁻¹) * r =
          p * r ^ 2 * p * (r⁻¹) ^ 2 := by group
      _ = r⁻¹ * (p * (r⁻¹) ^ 2 * p * r * r) := by
        rw [h9]
        group
      _ = (r⁻¹ * (p * (r⁻¹) ^ 2 * p * r)) * r := by group
  have h8p :
      (p * (r⁻¹) ^ 2 * p * r) * p =
        p * r ^ 2 * p * r⁻¹ := by
    apply mul_right_cancel (b := p)
    calc
      ((p * (r⁻¹) ^ 2 * p * r) * p) * p =
          p * (r⁻¹) ^ 2 * p * r := by
        have hp_mul : p * p = 1 := by simpa [pow_two] using hp
        simp only [mul_assoc, hp_mul, mul_one]
      _ = (p * r ^ 2 * p * r⁻¹) * p := h8.symm
  calc
    p * r ^ 2 * p * (r⁻¹) ^ 2 * p * r =
        (p * r ^ 2 * p * (r⁻¹) ^ 2) * (p * r) := by group
    _ = (p * r ^ 2 * p * (r⁻¹) ^ 2) *
        (r⁻¹ * p * r⁻¹ * p) := by rw [pr_rewrite hp hpr]
    _ = ((p * r ^ 2 * p * (r⁻¹) ^ 2) * r⁻¹) *
        p * r⁻¹ * p := by group
    _ = (r⁻¹ * (p * (r⁻¹) ^ 2 * p * r)) *
        p * r⁻¹ * p := by rw [h10ri]
    _ = r⁻¹ * ((p * (r⁻¹) ^ 2 * p * r) * p) * r⁻¹ * p := by group
    _ = r⁻¹ * (p * r ^ 2 * p * r⁻¹) * r⁻¹ * p := by
      rw [h8p]
    _ = r⁻¹ * (p * r ^ 2 * p * (r⁻¹) ^ 2 * p) := by
      simp only [pow_two, mul_assoc]

lemma bridge_eight_reverse {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) :
    (p * (r⁻¹) ^ 2 * p * r) * p = p * r ^ 2 * p * r⁻¹ := by
  have h8 := bridge_eight hp hr hpr
  have hp_mul : p * p = 1 := by simpa [pow_two] using hp
  apply mul_right_cancel (b := p)
  calc
    ((p * (r⁻¹) ^ 2 * p * r) * p) * p =
        p * (r⁻¹) ^ 2 * p * r := by
      simp only [mul_assoc, hp_mul, mul_one]
    _ = (p * r ^ 2 * p * r⁻¹) * p := h8.symm

/-- Twelve representatives for the right cosets of the cyclic subgroup
generated by `r` in the spherical `(2,3,5)` triangle group. -/
def representative {G : Type u} [Group G] (p r : G) : Fin 12 → G :=
  ![1,
    p,
    p * r,
    p * r⁻¹,
    p * r ^ 2,
    p * (r⁻¹) ^ 2,
    p * r ^ 2 * p,
    p * (r⁻¹) ^ 2 * p,
    p * r ^ 2 * p * r⁻¹,
    p * (r⁻¹) ^ 2 * p * r,
    p * r ^ 2 * p * (r⁻¹) ^ 2,
    p * r ^ 2 * p * (r⁻¹) ^ 2 * p]

lemma representative_mul_p {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) (i : Fin 12) :
    ∃ a : Subgroup.zpowers r, ∃ j : Fin 12,
      representative p r i * p = (a : G) * representative p r j := by
  let oneZ : Subgroup.zpowers r := 1
  let rZ : Subgroup.zpowers r := ⟨r, Subgroup.mem_zpowers r⟩
  let riZ : Subgroup.zpowers r := rZ⁻¹
  have hp_mul : p * p = 1 := by simpa [pow_two] using hp
  fin_cases i
  · exact ⟨oneZ, 1, by simp [oneZ, representative]⟩
  · exact ⟨oneZ, 0, by simp [oneZ, representative, hp_mul]⟩
  · refine ⟨riZ, 3, ?_⟩
    simpa [riZ, rZ, representative, mul_assoc] using core_relation hp hpr
  · refine ⟨rZ, 2, ?_⟩
    simpa [rZ, representative, mul_assoc] using inv_core_relation hp hpr
  · exact ⟨oneZ, 6, by simp [oneZ, representative]⟩
  · exact ⟨oneZ, 7, by simp [oneZ, representative]⟩
  · exact ⟨oneZ, 4, by simp [oneZ, representative, hp_mul, mul_assoc]⟩
  · exact ⟨oneZ, 5, by simp [oneZ, representative, hp_mul, mul_assoc]⟩
  · refine ⟨oneZ, 9, ?_⟩
    simpa [oneZ, representative] using bridge_eight hp hr hpr
  · refine ⟨oneZ, 8, ?_⟩
    simpa [oneZ, representative] using bridge_eight_reverse hp hr hpr
  · exact ⟨oneZ, 11, by simp [oneZ, representative]⟩
  · exact ⟨oneZ, 10, by simp [oneZ, representative, hp_mul, mul_assoc]⟩

lemma representative_mul_r {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) (i : Fin 12) :
    ∃ a : Subgroup.zpowers r, ∃ j : Fin 12,
      representative p r i * r = (a : G) * representative p r j := by
  let oneZ : Subgroup.zpowers r := 1
  let rZ : Subgroup.zpowers r := ⟨r, Subgroup.mem_zpowers r⟩
  let riZ : Subgroup.zpowers r := rZ⁻¹
  fin_cases i
  · exact ⟨rZ, 0, by simp [rZ, representative]⟩
  · exact ⟨oneZ, 2, by simp [oneZ, representative]⟩
  · exact ⟨oneZ, 4, by simp [oneZ, representative, pow_two, mul_assoc]⟩
  · exact ⟨oneZ, 1, by simp [oneZ, representative, mul_assoc]⟩
  · refine ⟨oneZ, 5, ?_⟩
    have h3 : r ^ 2 * r = (r⁻¹) ^ 2 := by
      calc
        r ^ 2 * r = r ^ 3 := (pow_succ r 2).symm
        _ = (r⁻¹) ^ 2 := cube_eq_inv_sq hr
    simpa [oneZ, representative, mul_assoc] using congrArg (fun x => p * x) h3
  · exact ⟨oneZ, 3, by simp [oneZ, representative, pow_two, mul_assoc]⟩
  · refine ⟨riZ, 7, ?_⟩
    simpa [riZ, rZ, representative, mul_assoc] using bridge_six hp hpr
  · exact ⟨oneZ, 9, by simp [oneZ, representative]⟩
  · exact ⟨oneZ, 6, by simp [oneZ, representative, mul_assoc]⟩
  · refine ⟨rZ, 10, ?_⟩
    simpa [rZ, representative, mul_assoc] using bridge_nine hp hr hpr
  · exact ⟨oneZ, 8, by simp [oneZ, representative, pow_two, mul_assoc]⟩
  · refine ⟨riZ, 11, ?_⟩
    simpa [riZ, rZ, representative, mul_assoc] using bridge_eleven hp hr hpr

/-- The sixty candidate normal forms: a power of `r`, followed by one of the
twelve representatives. -/
def normalSet {G : Type u} [Group G] (p r : G) : Set G :=
  Set.range fun q : Subgroup.zpowers r × Fin 12 =>
    (q.1 : G) * representative p r q.2

lemma normalSet_finite {G : Type u} [Group G] {p r : G}
    (hr : r ^ 5 = 1) : (normalSet p r).Finite := by
  have hrfin : IsOfFinOrder r := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨5, by norm_num, hr⟩
  letI : Finite (Subgroup.zpowers r) := finite_zpowers.mpr hrfin
  exact Set.finite_range _

lemma one_mem_normalSet {G : Type u} [Group G] (p r : G) :
    1 ∈ normalSet p r := by
  refine ⟨(1, 0), ?_⟩
  simp [representative]

lemma normalSet_mul_p {G : Type u} [Group G] {p r x : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) (hx : x ∈ normalSet p r) :
    x * p ∈ normalSet p r := by
  obtain ⟨⟨a, i⟩, rfl⟩ := hx
  obtain ⟨b, j, hij⟩ := representative_mul_p hp hr hpr i
  refine ⟨(a * b, j), ?_⟩
  change ((a : G) * (b : G)) * representative p r j =
    ((a : G) * representative p r i) * p
  calc
    (a : G) * (b : G) * representative p r j =
        (a : G) * ((b : G) * representative p r j) := by group
    _ = (a : G) * (representative p r i * p) := by rw [hij]
    _ = ((a : G) * representative p r i) * p := by group

lemma normalSet_mul_r {G : Type u} [Group G] {p r x : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) (hx : x ∈ normalSet p r) :
    x * r ∈ normalSet p r := by
  obtain ⟨⟨a, i⟩, rfl⟩ := hx
  obtain ⟨b, j, hij⟩ := representative_mul_r hp hr hpr i
  refine ⟨(a * b, j), ?_⟩
  change ((a : G) * (b : G)) * representative p r j =
    ((a : G) * representative p r i) * r
  calc
    (a : G) * (b : G) * representative p r j =
        (a : G) * ((b : G) * representative p r j) := by group
    _ = (a : G) * (representative p r i * r) := by rw [hij]
    _ = ((a : G) * representative p r i) * r := by group

lemma normalSet_mul_p_inv {G : Type u} [Group G] {p r x : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) (hx : x ∈ normalSet p r) :
    x * p⁻¹ ∈ normalSet p r := by
  have hp_mul : p * p = 1 := by simpa [pow_two] using hp
  have hp_inv : p⁻¹ = p := inv_eq_of_mul_eq_one_right hp_mul
  rw [hp_inv]
  exact normalSet_mul_p hp hr hpr hx

lemma normalSet_mul_r_inv {G : Type u} [Group G] {p r x : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) (hx : x ∈ normalSet p r) :
    x * r⁻¹ ∈ normalSet p r := by
  have h1 : x * r ∈ normalSet p r := normalSet_mul_r hp hr hpr hx
  have h2 : (x * r) * r ∈ normalSet p r := normalSet_mul_r hp hr hpr h1
  have h3 : ((x * r) * r) * r ∈ normalSet p r :=
    normalSet_mul_r hp hr hpr h2
  have h4 : (((x * r) * r) * r) * r ∈ normalSet p r :=
    normalSet_mul_r hp hr hpr h3
  rw [inv_eq_pow_four hr]
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h4

lemma closure_pair_le_normalSet {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1) :
    (Subgroup.closure ({p, r} : Set G) : Set G) ⊆ normalSet p r := by
  intro x hx
  induction hx using Subgroup.closure_induction_right with
  | one => exact one_mem_normalSet p r
  | mul_right x hx y hy hnormal =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact normalSet_mul_p hp hr hpr hnormal
      · exact normalSet_mul_r hp hr hpr hnormal
  | mul_inv_cancel x hx y hy hnormal =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact normalSet_mul_p_inv hp hr hpr hnormal
      · exact normalSet_mul_r_inv hp hr hpr hnormal

/-- The spherical triangle presentation has at most sixty elements. -/
theorem finite_of_pair_generates_of_orders_two_three_five
    {G : Type u} [Group G] {p r : G}
    (hp : p ^ 2 = 1) (hr : r ^ 5 = 1)
    (hpr : (p * r) ^ 3 = 1)
    (hgen : Subgroup.closure ({p, r} : Set G) = ⊤) : Finite G := by
  rw [← Set.finite_univ_iff]
  apply (normalSet_finite (p := p) hr).subset
  intro x hx
  apply closure_pair_le_normalSet hp hr hpr
  rw [hgen]
  exact Subgroup.mem_top x

end Submission.Triangle235
