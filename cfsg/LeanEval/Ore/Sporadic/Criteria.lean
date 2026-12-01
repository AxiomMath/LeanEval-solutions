module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Group

/-!
# Elementary criteria for membership in the commutator set

The commutator set `commutatorSet G` is closed under inverses and conjugation; an element `g` with
`x g x⁻¹ = g ^ k` and `k - 1` a unit modulo `orderOf g` is a commutator; `s ^ 2` is a commutator when
`s ~ s⁻¹`; elements conjugate to their inverse of odd order are commutators; `y z⁻¹` is a commutator
for conjugate `y, z`. These are the elementary facts used by the sporadic certificates (the
Ore-type criteria of Ore 1951 / Frobenius).
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

/-- (v) The commutator set is closed under inverses. -/
theorem inv_mem_commutatorSet {g : G} (h : g ∈ commutatorSet G) : g⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨b, a, (commutatorElement_inv a b).symm⟩

/-- (v) The commutator set is a union of conjugacy classes. -/
theorem conj_mem_commutatorSet {g : G} (h : g ∈ commutatorSet G) (c : G) :
    c * g * c⁻¹ ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨c * a * c⁻¹, c * b * c⁻¹, by simp [commutatorElement_def, mul_assoc]⟩

/-- (v) The commutator set is closed under conjugacy of elements. -/
theorem mem_commutatorSet_of_isConj {g h : G} (hc : IsConj g h) (hg : g ∈ commutatorSet G) :
    h ∈ commutatorSet G := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  rw [← hu]; exact conj_mem_commutatorSet hg u

/-- (i) If `x g x⁻¹ = g ^ k` and `k - 1` is invertible mod `orderOf g`, then `g` is a commutator. -/
theorem mem_commutatorSet_of_conj_zpow {g : G} (x : G) (k : ℤ)
    (hx : x * g * x⁻¹ = g ^ k) (hk : IsUnit (((k - 1 : ℤ)) : ZMod (orderOf g))) (hfin : 0 < orderOf g) :
    g ∈ commutatorSet G := by
  haveI : NeZero (orderOf g) := ⟨hfin.ne'⟩
  obtain ⟨u, hu⟩ := hk
  set m : ℤ := (((u⁻¹ : (ZMod (orderOf g))ˣ) : ZMod (orderOf g)).val : ℤ) with hm
  refine ⟨x, g ^ m, ?_⟩
  have h1 : x * g ^ m * x⁻¹ = g ^ (k * m) := by
    rw [show x * g ^ m * x⁻¹ = (x * g * x⁻¹) ^ m from (conj_zpow).symm, hx, ← zpow_mul]
  have h2 : g ^ ((k - 1) * m) = g := by
    have : g ^ ((k - 1) * m) = g ^ (1 : ℤ) := by
      rw [zpow_eq_zpow_iff_modEq, ← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [hm]
      simp only [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id', id_eq]
      have hu' : ((k : ZMod (orderOf g)) - 1) = u := by rw [hu]; push_cast; rfl
      rw [hu']
      simpa using u.mul_inv
    simpa using this
  have e : k * m + -m = (k - 1) * m := by ring
  rw [commutatorElement_def, h1, ← zpow_neg, ← zpow_add, e, h2]

/-- (i) special case: `g` conjugate to `g ^ 2`. -/
theorem mem_commutatorSet_of_conj_sq' {g : G} (x : G) (hx : x * g * x⁻¹ = g ^ 2) (hfin : 0 < orderOf g) :
    g ∈ commutatorSet G := by
  refine mem_commutatorSet_of_conj_zpow x 2 (by simpa using hx) (by norm_num) hfin

/-- (ii) If `s` is conjugate to `s⁻¹`, then `s ^ 2` is a commutator. -/
theorem sq_mem_commutatorSet_of_conj_inv {s : G} (c : G) (hc : c * s * c⁻¹ = s⁻¹) :
    s ^ 2 ∈ commutatorSet G := by
  refine ⟨s, c, ?_⟩
  have : c * s⁻¹ * c⁻¹ = s := by
    have := congrArg (·⁻¹) hc
    simpa [mul_assoc] using this
  rw [commutatorElement_def]
  calc s * c * s⁻¹ * c⁻¹ = s * (c * s⁻¹ * c⁻¹) := by simp [mul_assoc]
    _ = s ^ 2 := by rw [this, sq]

/-- (ii) A real element of odd order is a commutator. -/
theorem mem_commutatorSet_of_isConj_inv_of_odd {g : G} (hg : IsConj g g⁻¹)
    (hodd : Odd (orderOf g)) : g ∈ commutatorSet G := by
  obtain ⟨j, hj⟩ := hodd
  obtain ⟨c, hc⟩ := isConj_iff.mp hg
  have hs : (g ^ (j + 1)) ^ 2 = g := by
    rw [← pow_mul, show (j + 1) * 2 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  have := sq_mem_commutatorSet_of_conj_inv (G := G) (s := g ^ (j + 1)) c (by
    rw [← conj_pow, hc, inv_pow])
  rwa [hs] at this

/-- (iii) Elements of a subgroup commutator set are commutators in the ambient group. -/
theorem mem_commutatorSet_of_subgroup {H : Subgroup G} {g : H}
    (hg : g ∈ commutatorSet H) : (g : G) ∈ commutatorSet G := by
  obtain ⟨a, b, rfl⟩ := hg
  exact ⟨a, b, by simp [commutatorElement_def]⟩

/-- (iii) Image of a commutator under a hom. -/
theorem map_mem_commutatorSet {K : Type*} [Group K] (f : G →* K) {g : G}
    (hg : g ∈ commutatorSet G) : f g ∈ commutatorSet K := by
  obtain ⟨a, b, rfl⟩ := hg
  exact ⟨f a, f b, by simp [commutatorElement_def]⟩

/-- (iv) `y z⁻¹` is a commutator when `y` and `z` are conjugate. -/
theorem mul_inv_mem_commutatorSet_of_isConj {y z : G} (h : IsConj y z) :
    y * z⁻¹ ∈ commutatorSet G := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  refine ⟨y, u, ?_⟩
  rw [← hu]
  simp [commutatorElement_def, mul_assoc]

end CFSG.LeanEval.Ore
