module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Pgrp

/-!
# Isolation of 5-parts: `⟨cq₁,…,cq_m, z, f⟩` is a 5-group of order at least `5^(m+2)`

`cq_k = z^{e_k} · Pp q u_k` with `u_k` independent mod 5, `f` normalises `Q`, `f^5 = 1`, and `f` acts non-trivially on `Q/Z`.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData

attribute [local instance] qbCommGroup

variable {G : Type*} [Group G] (D : HeisData G)

/-- `Pp (pq D)` is additive in the exponent vector. -/
theorem Pp_add_pq (v w : Fin 6 → ℕ) : Pp (pq D) (v + w) = Pp (pq D) v * Pp (pq D) w := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  have := congrArg (fun x : Qb (pq D) => (x : Qt D)) (PQ_add (pq D) v w)
  simpa [coe_PQ] using this

/-- Powers of `Pp (pq D)`. -/
theorem Pp_pow_pq (u : Fin 6 → ℕ) (n : ℕ) : Pp (pq D) (fun k => n * u k) = Pp (pq D) u ^ n := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  have := congrArg (fun x : Qb (pq D) => (x : Qt D)) (PQ_pow (pq D) u n)
  simpa [coe_PQ] using this.symm

/-- `Pp (pq D) v` depends only on `v` mod 5. -/
theorem Pp_mod_pq (v : Fin 6 → ℕ) : Pp (pq D) v = Pp (pq D) (fun k => v k % 5) := by
  haveI : Fact (CommHyp (pq D)) := ⟨commHyp D⟩
  have := congrArg (fun x : Qb (pq D) => (x : Qt D)) (PQ_mod (pq D) (pq_pow5 D) v)
  simpa [coe_PQ] using this

/-- `Pp (pq D) 0 = 1`. -/
theorem Pp_zero_pq : Pp (pq D) (fun _ => 0) = 1 := by simp [Pp]

/-- Monomials lie in `Qsub D`. -/
theorem Pp_mem_Qsub (v : Fin 6 → ℕ) : Pp D.q v ∈ Qsub D := by
  have hmemq : ∀ i, D.q i ∈ Qsub D := fun i => Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  unfold Pp
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (Subgroup.pow_mem _ (hmemq 0) _)
    (Subgroup.pow_mem _ (hmemq 1) _)) (Subgroup.pow_mem _ (hmemq 2) _))
    (Subgroup.pow_mem _ (hmemq 3) _)) (Subgroup.pow_mem _ (hmemq 4) _))
    (Subgroup.pow_mem _ (hmemq 5) _)

/-- `z ∈ Qsub D`. -/
theorem z_mem_Qsub : D.z ∈ Qsub D := Subgroup.subset_closure (Or.inr rfl)

section Isol

variable {m : ℕ} (cq : Fin m → G) (e : Fin m → ℕ) (u : Fin m → Fin 6 → ℕ)
  (hcq : ∀ k, cq k = D.z ^ e k * Pp D.q (u k))

include hcq in
/-- The extra generators `cq k` lie in `Qsub D`. -/
theorem cq_mem_Qsub (k : Fin m) : cq k ∈ Qsub D := by
  rw [hcq k]; exact mul_mem (Subgroup.pow_mem _ (z_mem_Qsub D) _) (Pp_mem_Qsub D _)

include hcq in
/-- The image of `cq k` in the quotient is the monomial `Pp (pq D) (u k)`. -/
theorem piQ_cq (k : Fin m) : piQ D (cq k) = Pp (pq D) (u k) := by
  rw [hcq k, map_mul, map_pow, piQ_z D, one_pow, one_mul, piQ_Pp]

/-- `N = ⟨cq, z⟩` -/
@[expose] def Nsub : Subgroup G := Subgroup.closure (Set.range cq ∪ {D.z})

include hcq in
/-- `Nsub D cq ≤ Qsub D`. -/
theorem Nsub_le_Qsub : Nsub D cq ≤ Qsub D := by
  unfold Nsub
  rw [Subgroup.closure_le]
  rintro x (⟨k, rfl⟩ | rfl)
  · exact cq_mem_Qsub D cq e u hcq k
  · exact z_mem_Qsub D

/-- `z ∈ Nsub D cq`. -/
theorem z_mem_Nsub : D.z ∈ Nsub D cq := Subgroup.subset_closure (Or.inr rfl)

/-- `cq k ∈ Nsub D cq`. -/
theorem cq_mem_Nsub (k : Fin m) : cq k ∈ Nsub D cq := Subgroup.subset_closure (Or.inl ⟨k, rfl⟩)

include hcq in
/-- Lower bound for `|Nsub D cq|`. -/
theorem Nsub_card_ge [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (hind : ∀ d d' : Fin m → Fin 5,
      (∀ j : Fin 6, (∑ k, (d k : ℕ) * u k j) % 5 = (∑ k, (d' k : ℕ) * u k j) % 5) → d = d') :
    5 ^ (m + 1) ≤ Nat.card (Nsub D cq) := by
  let P : (Fin 6 → ℕ) → Prop := fun v => ∃ y ∈ Nsub D cq, piQ D y = Pp (pq D) v
  have hP0 : P (fun _ => 0) := ⟨1, one_mem _, by rw [map_one, Pp_zero_pq]⟩
  have hPadd : ∀ v w, P v → P w → P (v + w) := by
    rintro v w ⟨y, hy, hyv⟩ ⟨y', hy', hyw⟩
    exact ⟨y * y', mul_mem hy hy', by rw [map_mul, hyv, hyw, Pp_add_pq]⟩
  have hPk : ∀ (k : Fin m) (n : ℕ), P (fun j => n * u k j) := by
    intro k n
    exact ⟨cq k ^ n, Subgroup.pow_mem _ (cq_mem_Nsub D cq k) _, by
      rw [map_pow, piQ_cq D cq e u hcq, Pp_pow_pq]⟩
  have hPw : ∀ d : Fin m → ℕ, P (fun j => ∑ k, d k * u k j) := by
    intro d
    have : ∀ s : Finset (Fin m), P (fun j => ∑ k ∈ s, d k * u k j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hP0
      | insert a s ha ih =>
        have hf : (fun j => ∑ k ∈ insert a s, d k * u k j) =
            (fun j => d a * u a j) + (fun j => ∑ k ∈ s, d k * u k j) := by
          funext j; simp [Finset.sum_insert ha]
        rw [hf]
        exact hPadd _ _ (hPk a (d a)) ih
    exact this Finset.univ
  choose y hyN hyπ using fun d : Fin m → Fin 5 => hPw (fun k => (d k : ℕ))
  let g : Fin 5 × (Fin m → Fin 5) → Nsub D cq := fun x =>
    ⟨D.z ^ (x.1 : ℕ) * y x.2, mul_mem (Subgroup.pow_mem _ (z_mem_Nsub D cq) _) (hyN _)⟩
  have hinj : Function.Injective g := by
    rintro ⟨c, d⟩ ⟨c', d'⟩ h
    have h1 : D.z ^ (c : ℕ) * y d = D.z ^ (c' : ℕ) * y d' := congrArg Subtype.val h
    have h2 : Pp (pq D) (fun j => ∑ k, (d k : ℕ) * u k j) =
        Pp (pq D) (fun j => ∑ k, (d' k : ℕ) * u k j) := by
      rw [← hyπ d, ← hyπ d']
      have := congrArg (piQ D) h1
      rwa [map_mul, map_mul, map_pow, map_pow, piQ_z D, one_pow, one_pow, one_mul, one_mul] at this
    rw [Pp_mod_pq D, Pp_mod_pq D (fun j => ∑ k, (d' k : ℕ) * u k j)] at h2
    have hvv : List.ofFn (fun j : Fin 6 => (∑ k, (d k : ℕ) * u k j) % 5) =
        List.ofFn (fun j : Fin 6 => (∑ k, (d' k : ℕ) * u k j) % 5) := by
      apply pt_inj D hω
      · refine ⟨by simp, ?_⟩
        intro x hx
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
        exact Nat.mod_lt _ (by norm_num)
      · refine ⟨by simp, ?_⟩
        intro x hx
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
        exact Nat.mod_lt _ (by norm_num)
      · unfold pt; rw [vec_ofFn, vec_ofFn]; exact h2
    have hee : ∀ j : Fin 6, (∑ k, (d k : ℕ) * u k j) % 5 = (∑ k, (d' k : ℕ) * u k j) % 5 := by
      intro j
      have := congrFun (congrArg vec hvv) j
      rwa [vec_ofFn, vec_ofFn] at this
    have hdd := hind d d' hee
    subst hdd
    have h3 : D.z ^ (c : ℕ) = D.z ^ (c' : ℕ) := mul_right_cancel h1
    have h4 := pow_eq_pow_iff_modEq.1 h3
    rw [D.orderOf_z] at h4
    have : (c : ℕ) = c' := by
      have := h4; unfold Nat.ModEq at this
      have hc := c.2; have hc' := c'.2
      omega
    exact Prod.ext (Fin.ext this) rfl
  have := Nat.card_le_card_of_injective g hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, pow_succ, mul_comm] using this

/-- the group `⟨cq, z, f⟩` -/
@[expose] def Ssub (f : G) : Subgroup G := Subgroup.closure (Set.range cq ∪ {D.z, f})

variable (f : G) (F : List (List ℕ)) (c : Fin 6 → ℕ)
  (hf : ∀ i, f * D.q i * f⁻¹ = D.z ^ c i * Pp D.q (Amat F i)) (hf5 : f ^ 5 = 1)

/-- `Nsub D cq ≤ Ssub D cq f`. -/
theorem Nsub_le_Ssub : Nsub D cq ≤ Ssub D cq f :=
  Subgroup.closure_mono (Set.union_subset_union_right _ (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))

include hcq hf hf5 in
/-- `Ssub D cq f` is a 5-group. -/
theorem isPGroup_Ssub : IsPGroup 5 (Ssub D cq f) := by
  have hKn : Subgroup.zpowers f ≤ Subgroup.normalizer (Qfull D : Set G) :=
    (Subgroup.zpowers_le).2 (normalizes_Qfull D f F c hf hf5)
  have hT : IsPGroup 5 ↥(Subgroup.zpowers f ⊔ Qfull D) :=
    IsPGroup.to_sup_of_normal_right' (isPGroup_zpowers_of hf5) (isPGroup_Qfull D) hKn
  refine isPGroup_of_le' hT ?_
  unfold Ssub
  rw [Subgroup.closure_le]
  rintro x (⟨k, rfl⟩ | rfl | rfl)
  · exact Subgroup.mem_sup_right (Qsub_le_Qfull D (cq_mem_Qsub D cq e u hcq k))
  · exact Subgroup.mem_sup_right (Qsub_le_Qfull D (z_mem_Qsub D))
  · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)

include hcq hf hf5 in
/-- Lower bound for `|Ssub D cq f|`. -/
theorem Ssub_card_ge [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (hind : ∀ d d' : Fin m → Fin 5,
      (∀ j : Fin 6, (∑ k, (d k : ℕ) * u k j) % 5 = (∑ k, (d' k : ℕ) * u k j) % 5) → d = d')
    (hFne : ∃ v, Norm v ∧ mv F v ≠ v) :
    ∃ n, 5 ^ (m + 2) ≤ 5 ^ n ∧ Nat.card (Ssub D cq f) = 5 ^ n := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 (isPGroup_Ssub D cq e u hcq f F c hf hf5)
  have hfS : f ∈ Ssub D cq f := Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have hfN : f ∉ Nsub D cq := by
    intro hfN
    obtain ⟨v, hv, hne⟩ := hFne
    have h1 := Qsub_triv D f (Nsub_le_Qsub D cq e u hcq hfN) v
    have h2 : f • pt D v = pt D (mv F v) := rep_gen D f F c hf v
    rw [h2] at h1
    exact hne (pt_inj D hω _ _ (norm_mv F v) hv h1)
  have hle := Nsub_le_Ssub D cq f
  have hdvd : Nat.card (Nsub D cq) ∣ 5 ^ n := hn ▸ Subgroup.card_dvd_of_le hle
  obtain ⟨j, hjn, hj⟩ := (Nat.dvd_prime_pow (by norm_num)).1 hdvd
  have hjn' : j ≠ n := by
    rintro rfl
    have := Subgroup.eq_of_le_of_card_ge hle (by rw [hn, hj])
    exact hfN (this ▸ hfS)
  have hlt : j < n := lt_of_le_of_ne hjn hjn'
  have hlb := Nsub_card_ge D cq e u hcq hω hind
  rw [hj] at hlb
  have : m + 1 ≤ j := (Nat.pow_le_pow_iff_right (by norm_num)).1 hlb
  exact ⟨n, Nat.pow_le_pow_right (by norm_num) (by omega), hn⟩

include hcq hf hf5 in
/-- `5^(m+2)` divides the order of any finite group containing `cq`, `z`, `f`. -/
theorem five_pow_dvd_isol_pair [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (hind : ∀ d d' : Fin m → Fin 5,
      (∀ j : Fin 6, (∑ k, (d k : ℕ) * u k j) % 5 = (∑ k, (d' k : ℕ) * u k j) % 5) → d = d')
    (hFne : ∃ v, Norm v ∧ mv F v ≠ v)
    (H : Subgroup G) (hH1 : ∀ k, cq k ∈ H) (hH2 : D.z ∈ H) (hH3 : f ∈ H) :
    5 ^ (m + 2) ∣ Nat.card H := by
  obtain ⟨n, hn1, hn2⟩ := Ssub_card_ge D cq e u hcq f F c hf hf5 hω hind hFne
  have hle : Ssub D cq f ≤ H := by
    unfold Ssub
    rw [Subgroup.closure_le]
    rintro x (⟨k, rfl⟩ | rfl | rfl)
    exacts [hH1 k, hH2, hH3]
  have h1 : Nat.card (Ssub D cq f) ∣ Nat.card H := Subgroup.card_dvd_of_le hle
  rw [hn2] at h1
  exact (pow_dvd_pow 5 ((Nat.pow_le_pow_iff_right (by norm_num)).1 hn1)).trans h1

omit hcq hf hf5 in
/-- kernel form of independence implies the pair form -/
theorem hind_pair_of_ker {m : ℕ} (u : Fin m → Fin 6 → ℕ)
    (hker : ∀ d : Fin m → Fin 5, (∀ j : Fin 6, (∑ k, (d k : ℕ) * u k j) % 5 = 0) → d = 0) :
    ∀ d d' : Fin m → Fin 5,
      (∀ j : Fin 6, (∑ k, (d k : ℕ) * u k j) % 5 = (∑ k, (d' k : ℕ) * u k j) % 5) → d = d' := by
  intro d d' h
  let e : Fin m → Fin 5 := fun k => ⟨((d k : ℕ) + 4 * (d' k : ℕ)) % 5, Nat.mod_lt _ (by norm_num)⟩
  have he : e = 0 := by
    apply hker
    intro j
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ 5).2 (h j)
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff _ 5).1
    have hk : ∀ k, (((e k : ℕ) : ZMod 5)) = ((d k : ℕ) : ZMod 5) + 4 * ((d' k : ℕ) : ZMod 5) := by
      intro k
      simp only [e]
      rw [ZMod.natCast_mod]; push_cast; ring
    push_cast at h1 ⊢
    simp only [hk]
    have : ∑ k, (((d k : ℕ) : ZMod 5) + 4 * ((d' k : ℕ) : ZMod 5)) * (u k j : ZMod 5) =
        (∑ k, ((d k : ℕ) : ZMod 5) * (u k j : ZMod 5)) +
          4 * ∑ k, ((d' k : ℕ) : ZMod 5) * (u k j : ZMod 5) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, h1]
    have : (5 : ZMod 5) = 0 := by decide
    calc _ = 5 * ∑ k, ((d' k : ℕ) : ZMod 5) * (u k j : ZMod 5) := by ring
      _ = 0 := by rw [this, zero_mul]
  funext k
  have := congrFun he k
  have h2 : ((d k : ℕ) + 4 * (d' k : ℕ)) % 5 = 0 := by simpa [e] using congrArg Fin.val this
  have := (d k).2; have := (d' k).2
  apply Fin.ext; omega

include hcq hf hf5 in
/-- `5^(m+2)` divides the order of any finite group containing `cq`, `z`, `f` (kernel-form independence). -/
theorem five_pow_dvd_isol [Finite G]
    (hω : ∀ v w : List ℕ, Norm v → Norm w →
      (∀ i : Fin 6, D.phi (vec v) i % 5 = D.phi (vec w) i % 5) → v = w)
    (hker : ∀ d : Fin m → Fin 5, (∀ j : Fin 6, (∑ k, (d k : ℕ) * u k j) % 5 = 0) → d = 0)
    (hFne : ∃ v, Norm v ∧ mv F v ≠ v)
    (H : Subgroup G) (hH1 : ∀ k, cq k ∈ H) (hH2 : D.z ∈ H) (hH3 : f ∈ H) :
    5 ^ (m + 2) ∣ Nat.card H :=
  five_pow_dvd_isol_pair D cq e u hcq f F c hf hf5 hω (hind_pair_of_ker u hker) hFne H hH1 hH2 hH3

end Isol

end CFSG.LeanEval.Ore.M.C5B
