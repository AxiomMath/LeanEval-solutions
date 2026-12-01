module

public import CFSG.GroupTheory.SolvableHallNodes
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Coprime conjugacy in the presence of a normal `p`-subgroup

Schur–Zassenhaus-type conjugacy for a normal `p`-subgroup `R` (`exists_conj_eq_of_mul_mem`),
a parity fixed-point lemma for involutions (`exists_fixed_of_involutive_odd`), and the resulting
statement (`exists_conj_commute_of_coprime`, 7S-4): if `[c, w] ∈ R` for all `c` and `w` is an
involution then every `p'`-element has an `R`-conjugate commuting with `w`.  Used for the
"every element with a `p`-root commutes with an involution" arguments in `SevenS*`.
-/

public section

namespace CFSG.LeanEval.Ore

open Subgroup
open scoped Pointwise

variable {C : Type*} [Group C]

/-- An element of a normal `p`-subgroup whose order divides `n` with `p ∤ n` is trivial. -/
theorem eq_one_of_mem_pGroup_of_orderOf_dvd {p : ℕ} [Fact p.Prime] {R : Subgroup C}
    (hR : IsPGroup p R) {a : C} (ha : a ∈ R) {n : ℕ} (hn : ¬ p ∣ n) (hd : orderOf a ∣ n) :
    a = 1 := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hR) ⟨a, ha⟩
  rw [Subgroup.orderOf_mk] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simpa using hk
  · exfalso
    apply hn
    refine dvd_trans ?_ hd
    rw [hk]
    exact dvd_pow_self p hpos.ne'


variable [Finite C]

/-- Coprime conjugacy (Schur–Zassenhaus for a `p`-group): if `x'` is congruent to `x` modulo a normal
`p`-subgroup `R` and both are `p'`-elements, then `x'` is `R`-conjugate to `x`. -/
theorem exists_conj_eq_of_mul_mem {p : ℕ} [Fact p.Prime] (R : Subgroup C) [R.Normal]
    (hR : IsPGroup p R) {x x' : C} (hx : ¬ p ∣ orderOf x) (hx' : ¬ p ∣ orderOf x')
    (hxx : x⁻¹ * x' ∈ R) : ∃ r ∈ R, x' = r * x * r⁻¹ := by
  classical
  set H : Subgroup C := R ⊔ zpowers x with hH
  have hxH : x ∈ H := Subgroup.mem_sup_right (mem_zpowers x)
  have hRH : R ≤ H := le_sup_left
  have hx'H : x' ∈ H := by
    have : x' = x * (x⁻¹ * x') := by group
    rw [this]
    exact H.mul_mem hxH (hRH hxx)
  let N : Subgroup H := R.subgroupOf H
  let xH : H := ⟨x, hxH⟩
  let x'H : H := ⟨x', hx'H⟩
  have hNp : IsPGroup p N := by
    intro n
    obtain ⟨k, hk⟩ := hR ⟨n.1.1, n.2⟩
    exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
  have hNsolv : Group.IsSolvable N := by
    haveI := IsPGroup.isNilpotent hNp
    infer_instance
  -- complements
  have hcompl : ∀ {y : C} (hyH : y ∈ H), ¬ p ∣ orderOf y → y⁻¹ * x ∈ R →
      (N : Set H) * (zpowers (⟨y, hyH⟩ : H) : Set H) = Set.univ ∧
        N ⊓ zpowers (⟨y, hyH⟩ : H) = ⊥ := by
    intro y hyH hy hyx
    refine ⟨?_, ?_⟩
    swap
    · rw [← disjoint_iff]
      rw [disjoint_iff_inf_le]
      intro a ha
      obtain ⟨haN, haA⟩ := ha
      have h1 : a = 1 := by
        apply Subtype.ext
        apply eq_one_of_mem_pGroup_of_orderOf_dvd hR (a := (a : C)) haN hy
        have : orderOf (a : C) = orderOf a := Subgroup.orderOf_coe a
        rw [this]
        have h2 := Subgroup.orderOf_dvd_natCard _ haA
        rw [Nat.card_zpowers] at h2
        simpa [Subgroup.orderOf_mk] using h2
      simp [h1]
    · have hsup : R ⊔ zpowers y = H := by
        apply le_antisymm
        · exact sup_le hRH ((zpowers_le).mpr hyH)
        · rw [hH]
          refine sup_le le_sup_left ((zpowers_le).mpr ?_)
          have hc : x * y⁻¹ ∈ R := by
            have := Subgroup.Normal.conj_mem inferInstance _ hyx y
            simpa [mul_assoc] using this
          have : x = (x * y⁻¹) * y := by group
          rw [this]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hc) (Subgroup.mem_sup_right (mem_zpowers y))
      rw [Set.eq_univ_iff_forall]
      intro g
      have hg : (g : C) ∈ R ⊔ zpowers y := by rw [hsup]; exact g.2
      have hg' : (g : C) ∈ (R : Set C) * (zpowers y : Set C) := by
        rw [← Subgroup.normal_mul]; exact (SetLike.mem_coe).mpr hg
      obtain ⟨r, hr, a, ha, hra⟩ := hg'
      have haH : a ∈ H := hsup ▸ Subgroup.mem_sup_right ha
      have hrH : r ∈ H := hRH hr
      refine ⟨⟨r, hrH⟩, ?_, ⟨a, haH⟩, ?_, Subtype.ext hra⟩
      · exact hr
      · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ha
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simpa using hk)⟩
  obtain ⟨hxm, hxd⟩ := hcompl hxH hx (by simp)
  obtain ⟨hx'm, hx'd⟩ := hcompl hx'H hx' (by simpa using Subgroup.inv_mem _ hxx)
  have hA : N.IsComplement' (zpowers xH) :=
    isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hxd) hxm
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    obtain ⟨m, hm⟩ := hNp.exists_card_eq
    rw [hm, hA.symm.index_eq_card, Nat.card_zpowers]
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd (Fact.out)]
    simpa [xH, Subgroup.orderOf_mk] using hx
  obtain ⟨n, hn, hnK⟩ := CFSG.SolvableHall.solvable_normal_hall_complement_conjugacy N hNsolv hcop
    (H := zpowers xH) (K := zpowers x'H) hxm hx'm hxd hx'd
  have hmem : x'H ∈ zpowers x'H := mem_zpowers _
  rw [hnK] at hmem
  obtain ⟨a, ha, hax⟩ := Subgroup.mem_map.mp hmem
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ha
  have hnR : (n : C) ∈ R := hn
  have hxk : x' = (n : C)⁻¹ * x ^ k * (n : C) := by
    have := congrArg Subtype.val hax
    rw [← hk] at this
    simpa [x'H, xH] using this.symm
  have hrR : (n : C)⁻¹ ∈ R := Subgroup.inv_mem _ hnR
  have hxk' : x ^ k = (n : C) * x' * (n : C)⁻¹ := by
    rw [hxk]; group
  have hmemR : x⁻¹ * x ^ k ∈ R := by
    have e : x⁻¹ * x ^ k = (x⁻¹ * (n : C) * x) * (x⁻¹ * x') * (n : C)⁻¹ := by
      rw [hxk']; group
    rw [e]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ hxx) hrR
    have := Subgroup.Normal.conj_mem inferInstance _ hnR x⁻¹
    simpa using this
  have h1 : x⁻¹ * x ^ k = 1 := by
    refine eq_one_of_mem_pGroup_of_orderOf_dvd hR hmemR hx ?_
    have hm : x⁻¹ * x ^ k ∈ zpowers x :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (mem_zpowers x)) (zpow_mem (mem_zpowers x) k)
    have h2 := Subgroup.orderOf_dvd_natCard _ hm
    rwa [Nat.card_zpowers] at h2
  have h3 : x ^ k = x := by
    have := congrArg (x * ·) h1
    simpa using this
  refine ⟨(n : C)⁻¹, hrR, ?_⟩
  rw [hxk, h3]; group

/-- A finite involution `w` acting on a set of odd cardinality fixes a point. -/
theorem exists_fixed_of_involutive_odd {α : Type*} [Finite α] (f : α → α)
    (hf : ∀ a, f (f a) = a) (hodd : Odd (Nat.card α)) : ∃ a, f a = a := by
  classical
  haveI := Fintype.ofFinite α
  let g : Function.End α := f
  have hpow : g ^ 2 ^ 1 = 1 := by
    funext a
    show f (f a) = a
    exact hf a
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := g) hpow
  by_contra hne
  push Not at hne
  have h0 : Fintype.card (Function.fixedPoints g) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨a, ha⟩ => hne a ha⟩
  rw [h0, ← Nat.card_eq_fintype_card] at hmod
  have := (Nat.modEq_zero_iff_dvd.mp hmod)
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)

/-- **Coprime conjugation.** If `R` is a normal `p`-subgroup (`p` odd), `w` an involution with
`[c, w] ∈ R` for all `c`, and `x` a `p'`-element, then some `R`-conjugate of `x` commutes with `w`. -/
theorem exists_conj_commute_of_coprime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (R : Subgroup C)
    [R.Normal] (hR : IsPGroup p R) {w : C} (hw : w * w = 1)
    (hwC : ∀ c : C, c * w * c⁻¹ * w⁻¹ ∈ R) {x : C} (hx : ¬ p ∣ orderOf x) :
    ∃ s ∈ R, Commute w (s * x * s⁻¹) := by
  classical
  have hwinv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw
  set x' := w * x * w⁻¹ with hx'
  have hox' : orderOf x' = orderOf x := by
    rw [hx']
    exact MulEquiv.orderOf_eq (MulAut.conj w) x
  have hx'p : ¬ p ∣ orderOf x' := by rw [hox']; exact hx
  have hxx : x⁻¹ * x' ∈ R := by
    have := hwC x⁻¹
    simpa [hx', mul_assoc] using this
  obtain ⟨r, hr, hrx⟩ := exists_conj_eq_of_mul_mem R hR hx hx'p hxx
  letI : MulAction R C :=
    MulAction.compHom C ((ConjAct.toConjAct (G := C)).toMonoidHom.comp R.subtype)
  have hsmul : ∀ (s : R) (c : C), s • c = (s : C) * c * (s : C)⁻¹ := by
    intro s c
    show ConjAct.toConjAct (s : C) • c = _
    rw [ConjAct.smul_def]; simp
  have hfin : Finite (MulAction.orbit R x) := inferInstance
  obtain ⟨m, hm⟩ := hR.card_orbit x
  have hodd : Odd (Nat.card (MulAction.orbit R x)) := by
    rw [hm]
    exact Odd.pow ((Fact.out : p.Prime).odd_of_ne_two hp)
  have hmem : ∀ y ∈ MulAction.orbit R x, w * y * w⁻¹ ∈ MulAction.orbit R x := by
    rintro y ⟨s, rfl⟩
    have hs : w * (s : C) * w⁻¹ ∈ R := by
      simpa using Subgroup.Normal.conj_mem inferInstance _ s.2 w
    refine ⟨⟨w * (s : C) * w⁻¹ * r, Subgroup.mul_mem _ hs hr⟩, ?_⟩
    beta_reduce
    rw [hsmul, hsmul]
    have e : w * ((s : C) * x * (s : C)⁻¹) * w⁻¹
        = (w * s * w⁻¹) * (w * x * w⁻¹) * (w * s * w⁻¹)⁻¹ := by group
    rw [e, show w * x * w⁻¹ = r * x * r⁻¹ from hrx]
    group
  let f : MulAction.orbit R x → MulAction.orbit R x := fun y => ⟨w * y * w⁻¹, hmem _ y.2⟩
  have hf : ∀ a, f (f a) = a := by
    intro a
    apply Subtype.ext
    show w * (w * (a : C) * w⁻¹) * w⁻¹ = a
    have : w * (w * (a : C) * w⁻¹) * w⁻¹ = (w * w) * a * (w * w)⁻¹ := by group
    rw [this, hw]; simp
  obtain ⟨⟨y, s, rfl⟩, hy⟩ := exists_fixed_of_involutive_odd f hf hodd
  refine ⟨s, s.2, ?_⟩
  have h1 : w * (s • x) * w⁻¹ = s • x := congrArg Subtype.val hy
  rw [hsmul] at h1
  exact mul_inv_eq_iff_eq_mul.mp h1

/-- 7S-4 in the form of the task statement.  The hypotheses that `⟨z⟩` is central with `R/⟨z⟩`
abelian are not needed once Schur–Zassenhaus conjugacy (`exists_conj_eq_of_mul_mem`) is used; they
are kept so that the statement matches the piece description. -/
theorem exists_conj_commute_of_central_mod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (R : Subgroup C)
    [R.Normal] (hR : IsPGroup p R) (z : C) (_hzR : z ∈ R) (_hzc : ∀ c : C, c * z = z * c)
    (_hab : ∀ a ∈ R, ∀ b ∈ R, a * b * a⁻¹ * b⁻¹ ∈ zpowers z) {w : C} (hw : orderOf w = 2)
    (hwC : ∀ c : C, c * w * c⁻¹ * w⁻¹ ∈ R) {x : C} (hx : ¬ p ∣ orderOf x) :
    ∃ s ∈ R, Commute w (s * x * s⁻¹) :=
  exists_conj_commute_of_coprime hp R hR (by rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp hw.dvd) hwC hx

end CFSG.LeanEval.Ore
