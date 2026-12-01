module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Group
public import Mathlib.GroupTheory.Sylow

/-!
# `pair_cover_data`, leaf H: generic group identities

Stated for an arbitrary group so that `group`/`simp` never search instances on the concrete
`GL (Fin 12) (ZMod 3)` (with the Monster closure imported, that search takes > 30 min).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M

variable {G : Type*} [Group G]

/-- Conjugating the centralized element does not increase the centralizer in a subgroup
containing the conjugator. -/
theorem card_cent_conj_le [Finite G] (R : Subgroup G) (a h : G) (hh : h ∈ R) :
    Nat.card ↥(Subgroup.centralizer ({h * a * h⁻¹} : Set G) ⊓ R) ≤
      Nat.card ↥(Subgroup.centralizer ({a} : Set G) ⊓ R) := by
  refine Nat.card_le_card_of_injective
    (fun x => (⟨h⁻¹ * x.1 * h, ?_⟩ : ↥(Subgroup.centralizer ({a} : Set G) ⊓ R))) ?_
  · obtain ⟨hx1, hx2⟩ := Subgroup.mem_inf.1 x.2
    have hx : h * a * h⁻¹ * x.1 = x.1 * (h * a * h⁻¹) :=
      Subgroup.mem_centralizer_iff.1 hx1 _ (Set.mem_singleton _)
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_iff.2 fun g hg => ?_,
      R.mul_mem (R.mul_mem (R.inv_mem hh) hx2) hh⟩
    rw [Set.mem_singleton_iff.1 hg]
    calc a * (h⁻¹ * x.1 * h) = h⁻¹ * (h * a * h⁻¹ * x.1) * h := by group
      _ = h⁻¹ * (x.1 * (h * a * h⁻¹)) * h := by rw [hx]
      _ = h⁻¹ * x.1 * h * a := by group
  · intro x y hxy
    have h1 : h⁻¹ * x.1 * h = h⁻¹ * y.1 * h := congrArg Subtype.val hxy
    exact Subtype.ext (by simpa using h1)

/-- `card_cent_conj_le` with the conjugate given by an equation. -/
theorem card_cent_le_of_eq_conj [Finite G] (R : Subgroup G) {a b h : G} (hh : h ∈ R)
    (hb : b = h * a * h⁻¹) :
    Nat.card ↥(Subgroup.centralizer ({b} : Set G) ⊓ R) ≤
      Nat.card ↥(Subgroup.centralizer ({a} : Set G) ⊓ R) := by
  subst hb
  exact card_cent_conj_le R a h hh

/-- `C⁻¹ A C` has order dividing `3` if `A` does. -/
theorem conj_pow_three_eq_one {A : G} (C : G) (hA3 : A ^ 3 = 1) : (C⁻¹ * A * C) ^ 3 = 1 := by
  have : (C⁻¹ * A * C) ^ 3 = C⁻¹ * A ^ 3 * C := by
    have := conj_pow (a := C⁻¹) (b := A) (i := 3)
    simpa using this
  rw [this, hA3]; group

theorem conj_ne_one {A : G} (C : G) (hA1 : A ≠ 1) : C⁻¹ * A * C ≠ 1 := by
  intro h
  apply hA1
  have := congrArg (fun y => C * y * C⁻¹) h
  simpa [mul_assoc] using this

/-- If `c` and `C` commute with `y`, so does `c * C⁻¹`. -/
theorem mul_inv_comm_of_comm {c C y : G} (hcy : c * y = y * c) (hCy : y * C = C * y) :
    c * C⁻¹ * y = y * (c * C⁻¹) := by
  have hCy' : C⁻¹ * y = y * C⁻¹ := by
    calc C⁻¹ * y = C⁻¹ * (y * C) * C⁻¹ := by group
      _ = C⁻¹ * (C * y) * C⁻¹ := by rw [hCy]
      _ = y * C⁻¹ := by group
  calc c * C⁻¹ * y = c * (C⁻¹ * y) := by group
    _ = c * (y * C⁻¹) := by rw [hCy']
    _ = (c * y) * C⁻¹ := by group
    _ = y * c * C⁻¹ := by rw [hcy]
    _ = y * (c * C⁻¹) := by group

/-- Composing conjugations: from `c (C⁻¹ A C) = r c` get `(c C⁻¹) A (c C⁻¹)⁻¹ = r`. -/
theorem conj_mul_inv_eq {c C A r : G} (h : c * (C⁻¹ * A * C) = r * c) :
    c * C⁻¹ * A * (c * C⁻¹)⁻¹ = r := by
  calc c * C⁻¹ * A * (c * C⁻¹)⁻¹ = c * (C⁻¹ * A * C) * c⁻¹ := by group
    _ = r := by rw [h]; group

theorem mem_smul_sylow' {p : ℕ} (P : Sylow p G) (g x : G) :
    x ∈ ((g • P : Sylow p G) : Subgroup G) ↔ g⁻¹ * x * g ∈ (P : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have : g⁻¹ * (MulAut.conj g • s) * g = s := by
      simp [MulAut.smul_def, MulAut.conj_apply, mul_assoc]
    rw [this]; exact hs
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [MulAut.smul_def, mul_assoc]⟩

/-- **Sylow reduction.** If `P ≤ H` has the full `p`-part of `|H|` as order, every element of `H`
of order `p` is `H`-conjugate into `P`. -/
theorem exists_conj_mem_of_card_eq [Finite G] {H P : Subgroup G} (hPH : P ≤ H) {p : ℕ}
    [Fact p.Prime] (hP : Nat.card P = p ^ (Nat.card H).factorization p) {a : G} (ha : a ∈ H)
    (hap : a ^ p = 1) (ha1 : a ≠ 1) : ∃ C ∈ H, C⁻¹ * a * C ∈ P := by
  let P1 : Subgroup H := P.subgroupOf H
  have hP1card : Nat.card P1 = p ^ (Nat.card H).factorization p := by
    rw [show Nat.card P1 = Nat.card P from
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv, hP]
  let S1 : Sylow p H := Sylow.ofCard P1 hP1card
  have hS1 : (S1 : Subgroup H) = P1 := Sylow.coe_ofCard P1 hP1card
  let a' : H := ⟨a, ha⟩
  have ha'o : orderOf a' = p ^ 1 := by
    have e : orderOf a' = orderOf a := Subgroup.orderOf_mk a ha
    rw [e, pow_one]
    exact orderOf_eq_prime hap ha1
  have hpg : IsPGroup p (Subgroup.zpowers a') :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha'o])
  obtain ⟨Q, hQ⟩ := hpg.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H S1 Q
  have haQ : a' ∈ (Q : Subgroup H) := hQ (Subgroup.mem_zpowers a')
  have : a' ∈ ((g • S1 : Sylow p H) : Subgroup H) := by rw [hg]; exact haQ
  have hmem := (mem_smul_sylow' S1 g a').1 this
  rw [hS1] at hmem
  exact ⟨(g : G), g.2, Subgroup.mem_subgroupOf.1 hmem⟩

end CFSG.LeanEval.Ore.M
