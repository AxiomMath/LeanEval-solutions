module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Final
public import Mathlib.GroupTheory.Sylow

/-!
# `Q·⟨u₁,u₂⟩` is a 5-group
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

attribute [local instance] qbCommGroup

variable {G : Type*} [Group G] (D : HeisData G)

/-- A subgroup of a `p`-group is a `p`-group. -/
theorem isPGroup_of_le' {p : ℕ} {H K : Subgroup G} (hK : IsPGroup p K) (h : H ≤ K) :
    IsPGroup p H := by
  intro x
  obtain ⟨k, hk⟩ := hK ⟨x.1, h x.2⟩
  exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩

/-- `Qb (pq D)` is a 5-group. -/
theorem isPGroup_Qb : IsPGroup 5 (Qb (pq D)) := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  intro x
  refine ⟨1, ?_⟩
  obtain ⟨x, hx⟩ := x
  have key : ∀ y (hy : y ∈ Qb (pq D)), (⟨y, hy⟩ : Qb (pq D)) ^ 5 = 1 := by
    intro y hy
    refine Subgroup.closure_induction (p := fun y hy => (⟨y, hy⟩ : Qb (pq D)) ^ 5 = 1) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      exact Subtype.ext (pq_pow5 D i)
    · exact Subtype.ext (by simp)
    · intro y1 y2 h1 h2 e1 e2
      have : (⟨y1 * y2, mul_mem h1 h2⟩ : Qb (pq D)) = ⟨y1, h1⟩ * ⟨y2, h2⟩ := rfl
      rw [this, mul_pow, e1, e2]
      exact one_mul 1
    · intro y1 h1 e1
      have : (⟨y1⁻¹, inv_mem h1⟩ : Qb (pq D)) = (⟨y1, h1⟩ : Qb (pq D))⁻¹ := rfl
      rw [this, inv_pow, e1]
      exact inv_one
  have := key x hx
  simpa using congrArg Subtype.val this

/-- `⟨z⟩` is a 5-group. -/
theorem isPGroup_zpowers : IsPGroup 5 (Subgroup.zpowers D.z) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, D.orderOf_z]; norm_num)

/-- the full preimage of `Q/Z` -/
@[expose] def Qfull : Subgroup G := Subgroup.comap (piQ D) (Qb (pq D))

/-- `Qfull D` is a 5-group. -/
theorem isPGroup_Qfull : IsPGroup 5 (Qfull D) := by
  have hker : IsPGroup 5 (piQ D).ker := by
    have : (piQ D).ker = Subgroup.zpowers D.z := QuotientGroup.ker_mk' _
    rw [this]; exact isPGroup_zpowers D
  exact IsPGroup.comap_of_ker_isPGroup (isPGroup_Qb D) (piQ D) hker

/-- `Qsub D ≤ Qfull D`. -/
theorem Qsub_le_Qfull : Qsub D ≤ Qfull D := by
  unfold Qsub
  rw [Subgroup.closure_le]
  rintro x (⟨i, rfl⟩ | rfl)
  · exact Subgroup.subset_closure ⟨i, rfl⟩
  · show piQ D D.z ∈ Qb (pq D)
    rw [piQ_z D]; exact one_mem _

/-- Conjugation by `u` with matrix data preserves monomials in `Qfull`. -/
theorem conj_Qfull (u : G) (A : List (List ℕ)) (c : Fin 6 → ℕ)
    (hu : ∀ i, u * D.q i * u⁻¹ = D.z ^ c i * Pp D.q (Amat A i)) :
    ∀ h ∈ Qfull D, u * h * u⁻¹ ∈ Qfull D := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  intro h hh
  have hg' : ∀ i, piQ D u * pq D i * (piQ D u)⁻¹ = Pp (pq D) (Amat A i) := by
    intro i
    have := congrArg (piQ D) (hu i)
    rw [map_mul, map_mul, map_inv, map_mul, map_pow, piQ_z D, one_pow, one_mul, piQ_Pp] at this
    exact this
  have hle : (Qb (pq D)).map (MulAut.conj (piQ D u)).toMonoidHom ≤ Qb (pq D) := by
    rw [Qb, Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show (MulAut.conj (piQ D u)) (pq D i) ∈ Qb (pq D)
    rw [MulAut.conj_apply, hg' i]
    unfold Pp
    have hp : ∀ j, pq D j ∈ Qb (pq D) := fun j => Subgroup.subset_closure ⟨j, rfl⟩
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (Subgroup.pow_mem _ (hp 0) _)
      (Subgroup.pow_mem _ (hp 1) _)) (Subgroup.pow_mem _ (hp 2) _))
      (Subgroup.pow_mem _ (hp 3) _)) (Subgroup.pow_mem _ (hp 4) _))
      (Subgroup.pow_mem _ (hp 5) _)
  have hh' : piQ D h ∈ Qb (pq D) := hh
  have := hle ⟨piQ D h, hh', rfl⟩
  show piQ D (u * h * u⁻¹) ∈ Qb (pq D)
  rw [map_mul, map_mul, map_inv]
  simpa [MulAut.conj_apply] using this

/-- `u` normalises `Qfull D`. -/
theorem normalizes_Qfull (u : G) (A : List (List ℕ)) (c : Fin 6 → ℕ)
    (hu : ∀ i, u * D.q i * u⁻¹ = D.z ^ c i * Pp D.q (Amat A i)) (hu5 : u ^ 5 = 1) :
    u ∈ Subgroup.normalizer (Qfull D : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => conj_Qfull D u A c hu h hh, fun hh => ?_⟩
  -- iterate the conjugation four more times to get back `h`
  have iter : ∀ k : ℕ, ∀ x ∈ Qfull D, u ^ k * x * (u ^ k)⁻¹ ∈ Qfull D := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      have := ih (u * x * u⁻¹) (conj_Qfull D u A c hu x hx)
      have e : u ^ k * (u * x * u⁻¹) * (u ^ k)⁻¹ = u ^ (k + 1) * x * (u ^ (k + 1))⁻¹ := by
        rw [pow_succ', mul_inv_rev]; group
      rwa [e] at this
  have h4 := iter 4 _ hh
  have e : u ^ 4 * (u * h * u⁻¹) * (u ^ 4)⁻¹ = h := by
    have : u ^ 4 * u = 1 := by rw [← pow_succ]; exact hu5
    have hinv : (u ^ 4)⁻¹ = u := by
      rw [inv_eq_iff_mul_eq_one]; rw [← pow_succ]; exact hu5
    rw [hinv]
    calc u ^ 4 * (u * h * u⁻¹) * u = (u ^ 4 * u) * h * (u⁻¹ * u) := by group
      _ = h := by rw [this]; group
  rwa [e] at h4

/-- If `u ^ 5 = 1` then `⟨u⟩` is a 5-group. -/
theorem isPGroup_zpowers_of {u : G} (hu5 : u ^ 5 = 1) : IsPGroup 5 (Subgroup.zpowers u) := by
  intro x
  obtain ⟨x, hx⟩ := x
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  refine ⟨1, Subtype.ext ?_⟩
  show (u ^ m) ^ 5 ^ 1 = 1
  rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu5, one_zpow]

/-- Two commuting elements of order dividing 5 generate a 5-group. -/
theorem isPGroup_pair {u1 u2 : G} (h1 : u1 ^ 5 = 1) (h2 : u2 ^ 5 = 1) (hc : u1 * u2 = u2 * u1) :
    IsPGroup 5 (Subgroup.closure ({u1, u2} : Set G)) := by
  have hsup : IsPGroup 5 ↥(Subgroup.zpowers u1 ⊔ Subgroup.zpowers u2) := by
    refine IsPGroup.to_sup_of_normal_right' (isPGroup_zpowers_of h1) (isPGroup_zpowers_of h2) ?_
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro h
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    have hcm : Commute (u1 ^ m) u2 :=
      Commute.zpow_left (show Commute u1 u2 from hc) m
    constructor
    · intro hh
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
      have := (Commute.zpow_right hcm n).eq
      rw [this]; simpa using hh
    · intro hh
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hh
      have hh2 : (u1 ^ m)⁻¹ * u2 ^ n * u1 ^ m = u2 ^ n := by
        have := (Commute.zpow_right hcm n).eq
        rw [mul_assoc, ← this]; group
      have e : h = (u1 ^ m)⁻¹ * (u1 ^ m * h * (u1 ^ m)⁻¹) * u1 ^ m := by group
      rw [e, ← hn, hh2]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  refine isPGroup_of_le' hsup ?_
  rw [Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

/-- `5^9` divides `|G|`: `Q·⟨u₁,u₂⟩` is a 5-subgroup of order at least `5^9`. -/
theorem five_pow_nine_dvd [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (u1 u2 : G) (A1 A2 : List (List ℕ)) (c1 c2 : Fin 6 → ℕ)
    (hu1 : ∀ i, u1 * D.q i * u1⁻¹ = D.z ^ c1 i * Pp D.q (Amat A1 i))
    (hu2 : ∀ i, u2 * D.q i * u2⁻¹ = D.z ^ c2 i * Pp D.q (Amat A2 i))
    (h1 : u1 ^ 5 = 1) (h2 : u2 ^ 5 = 1) (hc : u1 * u2 = u2 * u1)
    (lvls : List Level) (hch : chainCheck [mv A1, mv A2] lvls = true)
    (hprod : 25 ≤ (lvls.map (fun lv => lv.T.length)).prod) :
    5 ^ 9 ∣ Nat.card G := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  set K : Subgroup G := Subgroup.closure ({u1, u2} : Set G) with hK
  set S : Subgroup G := K ⊔ Qsub D with hS
  have hKp : IsPGroup 5 K := isPGroup_pair h1 h2 hc
  have hKn : K ≤ Subgroup.normalizer (Qfull D : Set G) := by
    rw [hK, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact normalizes_Qfull D _ A1 c1 hu1 h1
    · exact normalizes_Qfull D _ A2 c2 hu2 h2
  have hT : IsPGroup 5 ↥(K ⊔ Qfull D) :=
    IsPGroup.to_sup_of_normal_right' hKp (isPGroup_Qfull D) hKn
  have hSp : IsPGroup 5 S := isPGroup_of_le' hT (sup_le_sup_left (Qsub_le_Qfull D) K)
  have hlb := lb_abQ D hω u1 u2 A1 A2 c1 c2 hu1 hu2 lvls hch
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hSp
  have h25 : 5 ^ 9 ≤ Nat.card S := by
    calc 5 ^ 9 = 25 * 5 ^ 7 := by norm_num
      _ ≤ (lvls.map (fun lv => lv.T.length)).prod * 5 ^ 7 := Nat.mul_le_mul_right _ hprod
      _ ≤ Nat.card S := hlb
  have h9 : 9 ≤ n := by
    by_contra hlt
    push Not at hlt
    have : 5 ^ n < 5 ^ 9 := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hdiv : 5 ^ 9 ∣ Nat.card S := by rw [hn]; exact pow_dvd_pow 5 h9
  exact hdiv.trans (Subgroup.card_subgroup_dvd_card S)

end CFSG.LeanEval.Ore.M.C5B
