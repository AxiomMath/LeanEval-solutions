module

public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.BridgeHolds
public import LeanEval.Ore.Sporadic.M3B.MainFinal
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbFinal
public import LeanEval.Ore.Sporadic.M3B.KerQ.Inst2
public import LeanEval.Ore.Sporadic.M3B.Leaf.Hlift
public import LeanEval.Ore.Sporadic.M3B.Leaf.HP13

/-!
# M-3B leaf `leaf_hHx_ge`

An order-11 element of `H0` has at least `11 * 54` elements in its `H0`-centraliser (input of `h11_of'`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

/-- Fixed points of conjugation by an element of order dividing `11` on an invariant set. -/
theorem card_modEq_fixed {G : Type*} [Group G] [Finite G] (x : G) (hx : x ^ 11 = 1) (S : Set G)
    (hS : ∀ s ∈ S, x * s * x⁻¹ ∈ S) :
    Nat.card S ≡ Nat.card {s : S // x * (s : G) * x⁻¹ = s} [MOD 11] := by
  classical
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  letI : Fintype S := Fintype.ofFinite S
  let f : Function.End S := fun s => ⟨x * s * x⁻¹, hS _ s.2⟩
  have hpow : ∀ n : ℕ, ∀ s : S, (((f ^ n) s : S) : G) = x ^ n * s * (x ^ n)⁻¹ := by
    intro n
    induction n with
    | zero =>
      intro s
      have : (f ^ 0) s = s := rfl
      rw [this]; simp
    | succ n ih =>
      intro s
      have : (f ^ (n + 1)) s = (f ^ n) (f s) := by rw [pow_succ]; rfl
      rw [this, ih]
      show x ^ n * (x * s * x⁻¹) * (x ^ n)⁻¹ = x ^ (n + 1) * s * (x ^ (n + 1))⁻¹
      rw [pow_succ', mul_inv_rev]; group
  have hf : f ^ 11 ^ 1 = 1 := by
    funext s
    apply Subtype.ext
    rw [pow_one, hpow]
    simp [hx]
    rfl
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 11) (n := 1) hf
  have e1 : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
  have e2 : Nat.card {s : S // x * (s : G) * x⁻¹ = s} = Fintype.card f.fixedPoints := by
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun s => by
      show _ ↔ f s = s
      rw [Subtype.ext_iff])
  rw [e1, e2]; exact h

/-- Abstract counting: an element `x` of order `11` of a finite group `G`, a hom `ρ` with kernel of
order `3^13`, and an involution `e` of the image commuting with `ρ x` give `|C_G(x)| ≥ 11·54`. -/
theorem card_cent_ge {G A : Type*} [Group G] [Finite G] [Group A] (ρ : G →* A) (x : G)
    (hx : orderOf x = 11) (hk : Nat.card ρ.ker = 3 ^ 13) (e : A) (he2 : orderOf e = 2)
    (he : e ∈ ρ.range) (hc : e * ρ x = ρ x * e) :
    11 * 54 ≤ Nat.card (Subgroup.centralizer {x}) := by
  classical
  set C := Subgroup.centralizer ({x} : Set G) with hC
  have hx11 : x ^ 11 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hmemC : ∀ s : G, s ∈ C ↔ x * s * x⁻¹ = s := fun s => by
    rw [hC, Subgroup.mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
    constructor <;> intro h <;> exact h.symm
  have hmod : ∀ n : ℕ, n < 3 → ¬ (3 ^ 13 ≡ 3 ^ n [MOD 11]) := by
    intro n hn; interval_cases n <;> decide
  -- Step 1: `C ∩ ker` has at least 27 elements
  have step1 : 27 ≤ Nat.card ↥(ρ.ker ⊓ C) := by
    have hS : ∀ s ∈ (ρ.ker : Set G), x * s * x⁻¹ ∈ (ρ.ker : Set G) :=
      fun s hs => ρ.normal_ker.conj_mem s hs x
    have h := card_modEq_fixed x hx11 (ρ.ker : Set G) hS
    have e1 : Nat.card (ρ.ker : Set G) = 3 ^ 13 := hk
    have e2 : Nat.card {s : (ρ.ker : Set G) // x * (s : G) * x⁻¹ = s} = Nat.card ↥(ρ.ker ⊓ C) := by
      apply Nat.card_congr
      exact
        { toFun := fun s => ⟨s.1.1, s.1.2, (hmemC _).2 s.2⟩
          invFun := fun s => ⟨⟨s.1, s.2.1⟩, (hmemC _).1 s.2.2⟩
          left_inv := fun s => rfl
          right_inv := fun s => rfl }
    rw [e1, e2] at h
    have hd : Nat.card ↥(ρ.ker ⊓ C) ∣ 3 ^ 13 := by
      rw [← hk]; exact Subgroup.card_dvd_of_le inf_le_left
    obtain ⟨a, ha, hca⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    rw [hca] at h ⊢
    by_cases h3 : a < 3
    · exact absurd h (hmod a h3)
    · calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Step 2: a fixed point in the fibre over `e`
  obtain ⟨t, ht, htx⟩ : ∃ t : G, ρ t = e ∧ x * t * x⁻¹ = t := by
    obtain ⟨z, hz⟩ := he
    have hS : ∀ s ∈ {t : G | ρ t = e}, x * s * x⁻¹ ∈ {t : G | ρ t = e} := by
      intro s hs
      simp only [Set.mem_setOf_eq] at hs ⊢
      rw [map_mul, map_mul, map_inv, hs, ← hc]; group
    have h := card_modEq_fixed x hx11 {t : G | ρ t = e} hS
    have e1 : Nat.card {t : G | ρ t = e} = 3 ^ 13 := by
      rw [← hk]
      symm
      apply Nat.card_congr
      exact
        { toFun := fun k => ⟨k.1 * z, by simp [hz, MonoidHom.mem_ker.mp k.2]⟩
          invFun := fun t => ⟨t.1 * z⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hz]
            have : ρ t.1 = e := t.2
            rw [this]; group⟩
          left_inv := fun k => by apply Subtype.ext; simp
          right_inv := fun t => by apply Subtype.ext; simp }
    by_contra hno
    have h0 : Nat.card {s : {t : G | ρ t = e} // x * (s : G) * x⁻¹ = s} = 0 := by
      rw [Nat.card_eq_zero]; left
      constructor
      rintro ⟨s, hs⟩
      exact hno ⟨s.1, s.2, hs⟩
    rw [e1, h0] at h
    exact absurd h (by decide)
  have htC : t ∈ C := (hmemC t).2 htx
  have hxC : x ∈ C := Subgroup.mem_centralizer_iff.2 (by simp)
  -- Step 3: count
  let φ : C →* A := ρ.comp C.subtype
  have hmul := Subgroup.card_ker_mul_card_range φ
  have hker : Nat.card φ.ker = Nat.card ↥(ρ.ker ⊓ C) := by
    have : φ.ker = (ρ.ker ⊓ C).subgroupOf C := by
      ext g; simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    rw [this]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have hox : orderOf (ρ x) = 11 := by
    have hd : orderOf (ρ x) ∣ 11 := hx ▸ orderOf_map_dvd ρ x
    rcases (Nat.dvd_prime (by norm_num)).1 hd with h1 | h1
    · exfalso
      have hxk : x ∈ ρ.ker := by rw [MonoidHom.mem_ker, ← orderOf_eq_one_iff, h1]
      have := Subgroup.orderOf_dvd_natCard ρ.ker hxk
      rw [hk, hx] at this
      have := (Nat.prime_iff.mp (by norm_num : Nat.Prime 11)).dvd_of_dvd_pow this
      omega
    · exact h1
  have hd11 : 11 ∣ Nat.card φ.range := by
    have hm : ρ x ∈ φ.range := ⟨⟨x, hxC⟩, rfl⟩
    have := Subgroup.orderOf_dvd_natCard φ.range hm
    rwa [hox] at this
  have hd2 : 2 ∣ Nat.card φ.range := by
    have hm : e ∈ φ.range := ⟨⟨t, htC⟩, ht⟩
    have := Subgroup.orderOf_dvd_natCard φ.range hm
    rwa [he2] at this
  have hd22 : 22 ∣ Nat.card φ.range :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 11) hd2 hd11
  haveI : Finite φ.range := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  have h22 : 22 ≤ Nat.card φ.range := Nat.le_of_dvd hpos hd22
  rw [hker] at hmul
  calc 11 * 54 = 27 * 22 := by norm_num
    _ ≤ Nat.card ↥(ρ.ker ⊓ C) * Nat.card φ.range := Nat.mul_le_mul step1 h22
    _ = Nat.card C := hmul

/-- An order-11 element of `H0` has at least `11 * 54` elements in its `H0`-centraliser (input of `h11_of'`). -/
theorem leaf_hHx_ge :
    ∀ x ∈ H0, orderOf x = 11 → 11 * 54 ≤ Nat.card ↥(H0 ⊓ Subgroup.centralizer {x}) := by
  intro x hx hox
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hB := bridge_holds
  have hcard := card_rhoH0_range
  have hker := KerQ.ker_rhoH0 hB hcard leaf_hlift leaf_hP13
  have hk : Nat.card rhoH0.ker = 3 ^ 13 := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe QQ_le_H0).toEquiv, card_QQ]
  have hneg := rhoH0_zH0_neg hB
  have h2 : orderOf (-1 : GL (Fin 12) (ZMod 3)) = 2 := by
    apply orderOf_eq_prime
    · simp
    · exact neg_one_ne_one_GL
  have key := card_cent_ge rhoH0 (⟨x, hx⟩ : H0) ((Subgroup.orderOf_mk x hx).trans hox) hk
    (-1) h2 ⟨_, hneg⟩ (by simp)
  refine le_trans key (le_of_eq ?_)
  apply Nat.card_congr
  exact
    { toFun := fun g => ⟨g.1.1, g.1.2, Subgroup.mem_centralizer_iff.2 (fun h hh => by
        rw [Set.mem_singleton_iff.1 hh]
        exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.1 g.2 _ (Set.mem_singleton _)))⟩
      invFun := fun g => ⟨⟨g.1, g.2.1⟩, Subgroup.mem_centralizer_iff.2 (fun h hh => by
        rw [Set.mem_singleton_iff.1 hh]
        exact Subtype.ext (Subgroup.mem_centralizer_iff.1 g.2.2 x (Set.mem_singleton _)))⟩
      left_inv := fun g => rfl
      right_inv := fun g => rfl }

end CFSG.LeanEval.Ore.M3B
