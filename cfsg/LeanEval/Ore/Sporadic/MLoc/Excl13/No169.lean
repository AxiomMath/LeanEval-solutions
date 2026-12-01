module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.HeisThirteen

/-!
# No element of order `169` in a finite group with a Heisenberg Sylow-13

If `g, d, c` satisfy the Heisenberg relations of `genD13W0, genD13W2, genD13W1`
(`c` central of order 13, `d g = g d c⁴`, `g¹³ = d¹³ = 1`), then `H = {c^k d^b g^a}` is a subgroup
of exponent 13; it is nonabelian, hence of order `≥ 13³`; if `13³` is the full 13-part of `|G|` it
is a Sylow 13-subgroup, so every 13-element has order dividing 13.
-/

public section

namespace CFSG.LeanEval.Ore.M

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteen

variable {G : Type*} [Group G]

section

variable {g d c : G}

/-- the Heisenberg submonoid `{c^k d^b g^a}` -/
def heisMon (hcg : c * g = g * c) (hcd : c * d = d * c)
    (hdg : d * g = g * (d * c ^ 4)) (hc13 : c ^ 13 = 1) : Submonoid G where
  carrier := {x | ∃ k b a : ℕ, x = c ^ k * d ^ b * g ^ a}
  one_mem' := ⟨0, 0, 0, by simp⟩
  mul_mem' := by
    have hcg' : Commute c g := hcg
    have hcd' : Commute c d := hcd
    rintro x y ⟨k, b, a, rfl⟩ ⟨k', b', a', rfl⟩
    refine ⟨k + k' + 9 * a * b', b + b', a + a', ?_⟩
    have h1 := gpow_dpow hcg hcd hdg hc13 a b'
    have hY : Commute (c ^ k') (d ^ b * g ^ a) :=
      (hcd'.pow_pow k' b).mul_right (hcg'.pow_pow k' a)
    have hZ : Commute (c ^ (9 * a * b')) (d ^ b) := hcd'.pow_pow _ b
    have hZ' : Commute (c ^ (9 * a * b')) (d ^ b') := hcd'.pow_pow _ b'
    calc c ^ k * d ^ b * g ^ a * (c ^ k' * d ^ b' * g ^ a')
        = c ^ k * ((d ^ b * g ^ a) * c ^ k') * d ^ b' * g ^ a' := by group
      _ = c ^ k * (c ^ k' * (d ^ b * g ^ a)) * d ^ b' * g ^ a' := by rw [← hY.eq]
      _ = c ^ k * c ^ k' * d ^ b * (g ^ a * d ^ b') * g ^ a' := by group
      _ = c ^ k * c ^ k' * d ^ b * (d ^ b' * g ^ a * c ^ (9 * a * b')) * g ^ a' := by rw [h1]
      _ = c ^ k * c ^ k' * c ^ (9 * a * b') * d ^ b * d ^ b' * g ^ a * g ^ a' := by
          have hcg2 : Commute (c ^ (9 * a * b')) (g ^ a) := hcg'.pow_pow _ a
          calc c ^ k * c ^ k' * d ^ b * (d ^ b' * g ^ a * c ^ (9 * a * b')) * g ^ a'
              = c ^ k * c ^ k' * d ^ b * d ^ b' * (g ^ a * c ^ (9 * a * b')) * g ^ a' := by group
            _ = c ^ k * c ^ k' * d ^ b * d ^ b' * (c ^ (9 * a * b') * g ^ a) * g ^ a' := by
                rw [← hcg2.eq]
            _ = c ^ k * c ^ k' * (d ^ b * d ^ b' * c ^ (9 * a * b')) * g ^ a * g ^ a' := by
                group
            _ = c ^ k * c ^ k' * (c ^ (9 * a * b') * (d ^ b * d ^ b')) * g ^ a * g ^ a' := by
                rw [← ((hcd'.pow_pow (9 * a * b') b).mul_right
                  (hcd'.pow_pow (9 * a * b') b')).eq]
            _ = _ := by group
      _ = c ^ (k + k' + 9 * a * b') * d ^ (b + b') * g ^ (a + a') := by
          rw [pow_add, pow_add, pow_add, pow_add]; group

/-- the Heisenberg subgroup (finite group: a submonoid is a subgroup) -/
def heisSub [Finite G] (hcg : c * g = g * c) (hcd : c * d = d * c)
    (hdg : d * g = g * (d * c ^ 4)) (hc13 : c ^ 13 = 1) : Subgroup G where
  toSubmonoid := heisMon hcg hcd hdg hc13
  inv_mem' := by
    intro x hx
    have h := (heisMon hcg hcd hdg hc13).pow_mem hx (orderOf x - 1)
    have e : x⁻¹ = x ^ (orderOf x - 1) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    rw [e]; exact h


/-- Every element of the Heisenberg subgroup `heisSub` has `x ^ 13 = 1`. -/
theorem pow13_of_mem_heisSub [Finite G] (hcg : c * g = g * c) (hcd : c * d = d * c)
    (hdg : d * g = g * (d * c ^ 4)) (hc13 : c ^ 13 = 1) (hg13 : g ^ 13 = 1) (hd13 : d ^ 13 = 1)
    {x : G} (hx : x ∈ heisSub hcg hcd hdg hc13) : x ^ 13 = 1 := by
  obtain ⟨k, b, a, rfl⟩ := hx
  exact heis_pow_thirteen hcg hcd hdg hc13 hg13 hd13 a b k

/-- The Heisenberg subgroup has order at least `13 ^ 3` (it is nonabelian of exponent 13). -/
theorem heisSub_card_ge [Finite G] (hcg : c * g = g * c) (hcd : c * d = d * c)
    (hdg : d * g = g * (d * c ^ 4)) (hc13 : c ^ 13 = 1) (hg13 : g ^ 13 = 1) (hd13 : d ^ 13 = 1)
    (hc1 : c ≠ 1) : 13 ^ 3 ≤ Nat.card (heisSub hcg hcd hdg hc13) := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  set H := heisSub hcg hcd hdg hc13 with hH
  have hHp : IsPGroup 13 H := fun x => ⟨1, Subtype.ext (by
    rw [Subgroup.coe_pow, Subgroup.coe_one, pow_one]
    exact pow13_of_mem_heisSub hcg hcd hdg hc13 hg13 hd13 x.2)⟩
  obtain ⟨n, hn⟩ := hHp.exists_card_eq
  have hdH : d ∈ H := ⟨0, 1, 0, by simp⟩
  have hgH : g ∈ H := ⟨0, 0, 1, by simp⟩
  by_contra hlt
  have hn3 : n < 3 := by
    by_contra h
    push Not at h
    exact hlt (by rw [hn]; exact Nat.pow_le_pow_right (by norm_num) h)
  have hcomm : ∀ a b : H, a * b = b * a := by
    interval_cases n
    · intro a b
      have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 (by simpa using hn)).1
      exact Subsingleton.elim _ _
    · intro a b
      haveI : Fact (Nat.Prime (Nat.card H)) := ⟨by rw [hn]; norm_num⟩
      haveI : IsCyclic H := isCyclic_of_prime_card (p := Nat.card H) rfl
      letI := IsCyclic.commGroup (α := H)
      exact mul_comm a b
    · exact IsPGroup.commutative_of_card_eq_prime_sq (p := 13) hn
  have hdg' : d * g = g * d := congrArg Subtype.val (hcomm ⟨d, hdH⟩ ⟨g, hgH⟩)
  have hc4 : c ^ 4 = 1 := by
    have h := hdg'.symm.trans hdg
    have e : d * c ^ 4 = d * 1 := by rw [mul_one]; exact (mul_left_cancel h).symm
    exact mul_left_cancel e
  apply hc1
  have h13 : c ^ 13 = (c ^ 4) ^ 3 * c := by rw [← pow_mul, ← pow_succ]
  rw [hc13, hc4] at h13
  simpa using h13.symm


open scoped Pointwise in
/-- no element has order `169` when the Heisenberg subgroup is a full Sylow 13-subgroup -/
theorem orderOf_ne_169 [Finite G] (hcg : c * g = g * c) (hcd : c * d = d * c)
    (hdg : d * g = g * (d * c ^ 4)) (hc13 : c ^ 13 = 1) (hg13 : g ^ 13 = 1) (hd13 : d ^ 13 = 1)
    (hc1 : c ≠ 1) (hG : (Nat.card G).factorization 13 = 3) (z : G) : orderOf z ≠ 169 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  intro hz
  set H := heisSub hcg hcd hdg hc13 with hH
  have hHp : IsPGroup 13 H := fun x => ⟨1, Subtype.ext (by
    rw [Subgroup.coe_pow, Subgroup.coe_one, pow_one]
    exact pow13_of_mem_heisSub hcg hcd hdg hc13 hg13 hd13 x.2)⟩
  obtain ⟨Q, hQ⟩ := hHp.exists_le_sylow
  have hQc : Nat.card (Q : Subgroup G) = 13 ^ 3 := by rw [Q.card_eq_multiplicity, hG]
  have hHge := heisSub_card_ge hcg hcd hdg hc13 hg13 hd13 hc1
  have hHQ : H = (Q : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge hQ (by rw [hQc]; exact hHge)
  have hzp : IsPGroup 13 (Subgroup.zpowers z) :=
    IsPGroup.of_card (n := 2) (by rw [Nat.card_zpowers, hz]; norm_num)
  obtain ⟨P, hP⟩ := hzp.exists_le_sylow
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq G P Q
  have hzP : z ∈ (P : Subgroup G) := hP (Subgroup.mem_zpowers z)
  have hmem : MulAut.conj m z ∈ (Q : Subgroup G) := by
    rw [← hm, Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hzP
  rw [← hHQ] at hmem
  have h13 := pow13_of_mem_heisSub hcg hcd hdg hc13 hg13 hd13 hmem
  have : z ^ 13 = 1 := by
    have h2 : (MulAut.conj m z) ^ 13 = MulAut.conj m (z ^ 13) := (map_pow _ _ _).symm
    rw [h2] at h13
    exact (MulAut.conj m).injective (by simpa using h13)
  have := orderOf_dvd_of_pow_eq_one this
  rw [hz] at this
  omega

end

end CFSG.LeanEval.Ore.M
