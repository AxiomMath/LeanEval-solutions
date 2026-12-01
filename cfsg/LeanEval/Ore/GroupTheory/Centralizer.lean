module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

/-!
# Centralisers, conjugation and cyclic Sylow subgroups

Generic finite-group lemmas extracted from the sporadic Monster glue:

* `card_inf_centralizer_equiv`, `card_inf_centralizer_conj`: the order of `C(u) ⊓ C(y)` is
  invariant under isomorphisms / conjugation;
* `orderOf_conj_mul_inv`;
* `card_centralizer_eq_of_orderOf_prime`, `exists_conj_mem_zpowers_prime`: if `p² ∤ |G|`, elements
  of order `p` generate Sylow subgroups, hence are conjugate up to powers;
* `dvd_card_centralizer_pow`;
* `exists_involution_commute_dvd_card_inf_centralizer`.
-/

public section

namespace CFSG.LeanEval.Ore.GroupTheory

open Subgroup


/-- `|C(e u) ∩ C(e y)| = |C(u) ∩ C(y)|` for a group isomorphism `e` -/
theorem card_inf_centralizer_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (u y : G) :
    Nat.card (centralizer ({e u} : Set H) ⊓ centralizer ({e y} : Set H) : Subgroup H) =
      Nat.card (centralizer ({u} : Set G) ⊓ centralizer ({y} : Set G) : Subgroup G) := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.symm.toEquiv ?_)
  intro g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := congrArg e.symm h1; simpa using this
    · have := congrArg e.symm h2; simpa using this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := congrArg e h1; simpa using this
    · have := congrArg e h2; simpa using this

/-- conjugation preserves the order of the intersection of two centralisers -/
theorem card_inf_centralizer_conj {G : Type*} [Group G] (c u y : G) :
    Nat.card (centralizer ({c * u * c⁻¹} : Set G) ⊓ centralizer ({c * y * c⁻¹} : Set G) :
      Subgroup G) =
      Nat.card (centralizer ({u} : Set G) ⊓ centralizer ({y} : Set G) : Subgroup G) := by
  simpa using card_inf_centralizer_equiv (MulAut.conj c) u y

/-- conjugation preserves the order of an element -/
theorem orderOf_conj_mul_inv {G : Type*} [Group G] (c y : G) : orderOf (c * y * c⁻¹) = orderOf y := by
  have := orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective y
  simpa [MulAut.conj_apply] using this

/-- If `p² ∤ |G|`, all elements of order `p` have centralisers of the same size
(their cyclic groups are Sylow `p`-subgroups, hence conjugate). -/
theorem card_centralizer_eq_of_orderOf_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp : ¬ p ^ 2 ∣ Nat.card G)
    {y y₀ : G} (hy : orderOf y = p) (hy₀ : orderOf y₀ = p) :
    Nat.card (centralizer ({y} : Set G)) = Nat.card (centralizer ({y₀} : Set G)) := by
  have key : ∀ z : G, orderOf z = p → ∃ P : Sylow p G, (P : Subgroup G) = zpowers z := by
    intro z hz
    have hyp : IsPGroup p (zpowers z) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one])
    obtain ⟨P, hP⟩ := hyp.exists_le_sylow
    refine ⟨P, ?_⟩
    symm
    apply Subgroup.eq_of_le_of_card_ge hP
    obtain ⟨m, hm⟩ := P.isPGroup.exists_card_eq
    have hdvd : Nat.card (P : Subgroup G) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
    rw [hm] at hdvd ⊢
    rw [Nat.card_zpowers, hz]
    have : m ≤ 1 := by
      by_contra hc
      exact hp ((pow_dvd_pow p (show 2 ≤ m by omega)).trans hdvd)
    interval_cases m
    · exact (Fact.out : p.Prime).one_le
    · simp
  obtain ⟨P, hP⟩ := key y hy
  obtain ⟨Q, hQ⟩ := key y₀ hy₀
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  have hmem : ∀ x : G, x ∈ (Q : Subgroup G) ↔ g⁻¹ * x * g ∈ (P : Subgroup G) := by
    intro x
    rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp [MulAut.conj_apply]
  have hc : ∀ z : G, centralizer (zpowers z : Set G) = centralizer {z} := by
    intro z
    ext x
    simp only [mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, SetLike.mem_coe]
    constructor
    · intro h; exact h z (mem_zpowers z)
    · intro h y hy
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hy
      exact ((show Commute z x from h).zpow_left n).eq
  rw [← hc, ← hc, ← hP, ← hQ]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj g⁻¹).toEquiv ?_)
  intro x
  simp only [Subgroup.mem_centralizer_iff, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    MulAut.conj_apply, inv_inv, SetLike.mem_coe]
  constructor
  · intro h a ha
    have := h (g * a * g⁻¹) ((hmem _).2 (by simpa [mul_assoc] using ha))
    calc a * (g⁻¹ * x * g) = g⁻¹ * ((g * a * g⁻¹) * x) * g := by group
      _ = g⁻¹ * (x * (g * a * g⁻¹)) * g := by rw [this]
      _ = _ := by group
  · intro h b hb
    have hb' := (hmem b).1 hb
    have := h _ hb'
    calc b * x = g * ((g⁻¹ * b * g) * (g⁻¹ * x * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * x * g) * (g⁻¹ * b * g)) * g⁻¹ := by rw [this]
      _ = _ := by group

/-- two elements of prime order `p` in a finite group whose order is not divisible by `p²`:
a conjugate of the first lies in the cyclic group generated by the second. -/
theorem exists_conj_mem_zpowers_prime {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {y h : G} (hy : orderOf y = p) (hh : orderOf h = p) (hG : ¬ p ^ 2 ∣ Nat.card G) :
    ∃ g : G, g⁻¹ * y * g ∈ Subgroup.zpowers h := by
  have key : ∀ z : G, orderOf z = p → ∃ P : Sylow p G, (P : Subgroup G) = Subgroup.zpowers z := by
    intro z hz
    have hc : Nat.card (Subgroup.zpowers z) = p ^ 1 := by rw [Nat.card_zpowers, hz]; simp
    refine ⟨(IsPGroup.of_card hc).toSylow ?_, rfl⟩
    intro hd
    have h1 := Subgroup.card_mul_index (Subgroup.zpowers z)
    rw [hc] at h1
    obtain ⟨k, hk⟩ := hd
    apply hG
    rw [← h1, hk]
    exact ⟨k, by ring⟩
  obtain ⟨P, hP⟩ := key h hh
  obtain ⟨Q, hQ⟩ := key y hy
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  have hyQ : y ∈ (Q : Subgroup G) := hQ ▸ Subgroup.mem_zpowers y
  rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at hyQ
  obtain ⟨s, hs, hsy⟩ := hyQ
  refine ⟨g, ?_⟩
  have : s = g⁻¹ * y * g := by rw [← hsy]; simp [MulAut.conj_apply, mul_assoc]
  rw [← this, ← hP]
  exact hs

section
variable {G : Type*} [Group G] [Finite G]

/-- if `e` has order `p * m`, then `e ^ m` has order `p` and its centraliser has order divisible
by `m` (it contains `e ^ p`, of order `m`). -/
theorem dvd_card_centralizer_pow {e : G} {p m : ℕ} (hpm : 0 < p * m) (he : orderOf e = p * m) :
    orderOf (e ^ m) = p ∧ m ∣ Nat.card (centralizer ({e ^ m} : Set G)) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hpm)
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hpm)
  refine ⟨?_, ?_⟩
  · rw [orderOf_pow' e hm.ne', he, Nat.gcd_mul_left_left]
    exact Nat.mul_div_cancel _ hm
  · have hmem : e ^ p ∈ centralizer ({e ^ m} : Set G) :=
      mem_centralizer_singleton_iff.2 ((Commute.refl e).pow_pow _ _).eq
    have h := orderOf_dvd_natCard (⟨e ^ p, hmem⟩ : centralizer ({e ^ m} : Set G))
    rw [Subgroup.orderOf_mk, orderOf_pow' e hp.ne', he, Nat.gcd_mul_right_left,
      Nat.mul_div_cancel_left _ hp] at h
    exact h
end

/-- in a finite group, if `16 ∣ |C(y)|` there is an involution `α` commuting with `y` such that
`16 ∣ |C(α) ∩ C(y)|`. -/
theorem exists_involution_commute_dvd_card_inf_centralizer {G : Type*} [Group G] [Finite G] (y : G)
    (h16 : 16 ∣ Nat.card (Subgroup.centralizer ({y} : Set G))) :
    ∃ α : G, orderOf α = 2 ∧ α * y = y * α ∧
      16 ∣ Nat.card (Subgroup.centralizer ({α} : Set G) ⊓ Subgroup.centralizer ({y} : Set G) :
        Subgroup G) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := ↥(Subgroup.centralizer ({y} : Set G)))
    2 (n := 4) (by simpa using h16)
  have hSp : IsPGroup 2 S := IsPGroup.of_card hS
  haveI : Nontrivial S := Finite.one_lt_card_iff_nontrivial.1 (by rw [hS]; norm_num)
  haveI : Nontrivial (Subgroup.center S) := hSp.center_nontrivial
  have hZp : IsPGroup 2 (Subgroup.center S) := hSp.to_subgroup _
  have hdv : 2 ∣ Nat.card (Subgroup.center S) := by
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hZp
    have : k ≠ 0 := by
      rintro rfl
      have h1 := Finite.one_lt_card_iff_nontrivial.2 (inferInstance : Nontrivial (Subgroup.center S))
      rw [hk] at h1; simp at h1
    rw [hk]; exact dvd_pow_self 2 this
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center S) 2 hdv
  set a : S := z.1
  set b : ↥(Subgroup.centralizer ({y} : Set G)) := a.1
  set α : G := b.1 with hαdef
  have hα : orderOf α = 2 := by
    rw [hαdef, Subgroup.orderOf_coe, Subgroup.orderOf_coe, Subgroup.orderOf_coe]; exact hz
  have hyc : α * y = y * α := Subgroup.mem_centralizer_singleton_iff.1 b.2
  let S' : Subgroup G := S.map (Subgroup.centralizer ({y} : Set G)).subtype
  have hS' : Nat.card S' = 16 := by
    rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)]; simpa using hS
  have hle : S' ≤ Subgroup.centralizer ({α} : Set G) ⊓ Subgroup.centralizer ({y} : Set G) := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩
    · have := Subgroup.mem_center_iff.1 z.2 ⟨s, hs⟩
      have h2 := congrArg (fun w : S => w.1.1) this
      simpa using h2
    · exact Subgroup.mem_centralizer_singleton_iff.1 s.2
  exact ⟨α, hα, hyc, hS' ▸ Subgroup.card_dvd_of_le hle⟩

end CFSG.LeanEval.Ore.GroupTheory
