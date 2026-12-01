module

public import LeanEval.Ore.Sporadic.MLoc.C5B.FinalGlue
public import Mathlib.GroupTheory.Sylow

/-!
# C(5B), C5B-G: `H_5B_2C` from the structure of `C(5B)` (class facts as hypotheses)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open Pointwise CFSG.HardMathSupport.Dickson.I271 CFSG.Monster.Generated CFSG.Monster.Existence

/-- an element generating a 2-subgroup is conjugate into any subgroup carrying the full 2-part -/
theorem exists_conj_into_of_two_part {S : Type*} [Group S] [Finite S] (H : Subgroup S)
    (h : (Nat.card S).factorization 2 = (Nat.card H).factorization 2) (f : S)
    (hf : IsPGroup 2 (Subgroup.zpowers f)) : ∃ s : S, s⁻¹ * f * s ∈ H := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P0⟩ : Nonempty (Sylow 2 H) := inferInstance
  let P1 : Subgroup S := (P0 : Subgroup H).map H.subtype
  have hP1c : Nat.card P1 = 2 ^ (Nat.card S).factorization 2 := by
    rw [Subgroup.card_map_of_injective H.subtype_injective, P0.card_eq_multiplicity, h]
  let P1s : Sylow 2 S := Sylow.ofCard P1 hP1c
  obtain ⟨Q, hQ⟩ := hf.exists_le_sylow
  obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S P1s Q
  have hfQ : f ∈ (Q : Subgroup S) := hQ (Subgroup.mem_zpowers f)
  rw [← hs, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hfQ
  refine ⟨s, ?_⟩
  have h1 : (MulAut.conj s)⁻¹ • f = s⁻¹ * f * s := by
    rw [MulAut.smul_def, ← map_inv MulAut.conj, MulAut.conj_apply]; simp
  rw [h1] at hfQ
  obtain ⟨y, hy, hyf⟩ := hfQ
  rw [← hyf]
  exact y.2

/-- The 2-adic valuation of `2^k * m` with `m` odd is `k`. -/
theorem factorization_two_mul_odd (k m : ℕ) (hm : Odd m) :
    (2 ^ k * m).factorization 2 = k := by
  have hm0 : m ≠ 0 := by rintro rfl; exact absurd hm (by decide)
  rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hd)), add_zero]

/-- If `u` is conjugate to `x ^ k` (`x` of order 5, `5 ∤ k`), some `c` conjugates `C(u)` onto `C(x)`: `y ∈ C(u) ↔ c⁻¹ y c ∈ C(x)`. -/
theorem exists_conj_cent {x u : Gmat} (hx : orderOf x = 5) {k : ℕ} (hk : ¬ 5 ∣ k)
    (h : IsConj (x ^ k) u) :
    ∃ c : Gmat, ∀ y, y ∈ Subgroup.centralizer ({u} : Set Gmat) ↔
      c⁻¹ * y * c ∈ Subgroup.centralizer ({x} : Set Gmat) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine ⟨c, fun y => ?_⟩
  rw [← centralizer_pow_eq_of_orderOf_five hx hk, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, ← hc]
  constructor
  · intro hy
    calc c⁻¹ * y * c * x ^ k = c⁻¹ * (y * (c * x ^ k * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * x ^ k * c⁻¹) * y) * c := by rw [hy]
      _ = x ^ k * (c⁻¹ * y * c) := by group
  · intro hy
    calc y * (c * x ^ k * c⁻¹) = c * (c⁻¹ * y * c * x ^ k) * c⁻¹ := by group
      _ = c * (x ^ k * (c⁻¹ * y * c)) * c⁻¹ := by rw [hy]
      _ = (c * x ^ k * c⁻¹) * y := by group

/-- The 2-part of `5^7 · 1209600` is `2^8` (exponent 8). -/
theorem two_part_C_z : (5 ^ 7 * 1209600 : ℕ).factorization 2 = 8 := by
  have : (5 ^ 7 * 1209600 : ℕ) = 2 ^ 8 * 369140625 := by norm_num
  rw [this]; exact factorization_two_mul_odd 8 _ (by decide)

/-- The 2-part of `6048000` is `2^8` (exponent 8). -/
theorem two_part_C_w : (6048000 : ℕ).factorization 2 = 8 := by
  have : (6048000 : ℕ) = 2 ^ 8 * 23625 := by norm_num
  rw [this]; exact factorization_two_mul_odd 8 _ (by decide)

/-- **C5B-G.** `H_5B_2C` from the order of `C(z)`, the order of `C(z) ⊓ C(w)`, and the class fact
`hsq` (every order-4 element of `C(z) ⊓ C(w)` squares into the class of `w` or of `v`). -/
theorem h5B2C_of_structure [Finite Gmat] (z w v : Gmat) (hz5 : orderOf z = 5)
    (hzx : ∃ k, IsConj (xFiveB ^ k) z)
    (hcardz : Nat.card (Subgroup.centralizer ({z} : Set Gmat)) = 5 ^ 7 * 1209600)
    (hCw : Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)) = 6048000)
    (hw : IsConj w xGmat) (hv : IsConj v xGmat)
    (hsq : ∀ f ∈ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat),
      orderOf f = 4 → IsConj w (f ^ 2) ∨ IsConj v (f ^ 2))
    (hnot : ¬ IsConj tGmat xGmat) :
    ∀ g : Gmat, 5 ∣ orderOf g → 4 ∣ orderOf g →
      (∃ k, IsConj (xFiveB ^ k) (g ^ (orderOf g / 5))) →
      ¬ IsConj tGmat (g ^ (orderOf g / 2)) := by
  intro g h5 h4 ⟨k, hk⟩ hconj
  have hopos : 0 < orderOf g := orderOf_pos g
  obtain ⟨m, hm⟩ := h4
  have ho5 : 5 ∣ orderOf g := h5
  set o := orderOf g with hodef
  set z1 := g ^ (o / 5) with hz1def
  set f := g ^ (o / 4) with hfdef
  have hz1 : orderOf z1 = 5 := by
    rw [hz1def, orderOf_pow_of_dvd (by omega) (Nat.div_dvd_of_dvd ho5)]
    exact Nat.div_div_self ho5 (by omega)
  have hf4 : orderOf f = 4 := by
    rw [hfdef, orderOf_pow_of_dvd (by omega) (Nat.div_dvd_of_dvd ⟨m, hm⟩)]
    exact Nat.div_div_self ⟨m, hm⟩ (by omega)
  have hfsq : f ^ 2 = g ^ (o / 2) := by
    rw [hfdef, ← pow_mul]; congr 1; omega
  have hfz : f * z1 = z1 * f := (Commute.pow_pow_self g _ _).eq
  -- transport the situation to `z`
  have hk5 : ¬ 5 ∣ k := by
    intro hd
    obtain ⟨j, rfl⟩ := hd
    have h1 : xFiveB ^ (5 * j) = 1 := by
      rw [pow_mul, ← orderOf_xFiveB, pow_orderOf_eq_one, one_pow]
    rw [h1] at hk
    have : z1 = 1 := isConj_one_left.1 hk.symm
    rw [this, orderOf_one] at hz1
    exact absurd hz1 (by decide)
  obtain ⟨k0, hk0⟩ := hzx
  have hk05 : ¬ 5 ∣ k0 := by
    intro hd
    obtain ⟨j, rfl⟩ := hd
    have h1 : xFiveB ^ (5 * j) = 1 := by
      rw [pow_mul, ← orderOf_xFiveB, pow_orderOf_eq_one, one_pow]
    rw [h1] at hk0
    have : z = 1 := isConj_one_left.1 hk0.symm
    rw [this, orderOf_one] at hz5
    exact absurd hz5 (by decide)
  obtain ⟨c1, hc1⟩ := exists_conj_cent orderOf_xFiveB hk5 hk
  obtain ⟨c0, hc0⟩ := exists_conj_cent orderOf_xFiveB hk05 hk0
  have hfC : c1⁻¹ * f * c1 ∈ Subgroup.centralizer ({xFiveB} : Set Gmat) :=
    (hc1 f).1 (Subgroup.mem_centralizer_singleton_iff.2 hfz)
  set f1 : Gmat := c0 * (c1⁻¹ * f * c1) * c0⁻¹ with hf1def
  have hf1z : f1 ∈ Subgroup.centralizer ({z} : Set Gmat) := by
    refine (hc0 f1).2 ?_
    have : c0⁻¹ * f1 * c0 = c1⁻¹ * f * c1 := by rw [hf1def]; group
    rw [this]; exact hfC
  have hf1o : orderOf f1 = 4 := by
    have := MulEquiv.orderOf_eq (MulAut.conj (c0 * c1⁻¹)) f
    have e : (MulAut.conj (c0 * c1⁻¹)) f = f1 := by
      simp only [MulAut.conj_apply, hf1def]; group
    rw [e, hf4] at this
    exact this
  have hf1sq : IsConj (g ^ (o / 2)) (f1 ^ 2) := by
    refine isConj_iff.2 ⟨c0 * c1⁻¹, ?_⟩
    have e : f1 = (c0 * c1⁻¹) * f * (c0 * c1⁻¹)⁻¹ := by rw [hf1def]; group
    rw [← hfsq, e, conj_pow]
  -- Sylow: conjugate `f1` into `C(z) ⊓ C(w)`
  set S := Subgroup.centralizer ({z} : Set Gmat) with hS
  set Cw := Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat) with hCwdef
  let H : Subgroup S := Cw.subgroupOf S
  have hHcard : Nat.card H = Nat.card Cw :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : Cw ≤ S)).toEquiv
  have h2 : (Nat.card S).factorization 2 = (Nat.card H).factorization 2 := by
    rw [hHcard, hCw, hcardz, two_part_C_z, two_part_C_w]
  let f1S : S := ⟨f1, hf1z⟩
  have hf1S : orderOf f1S = 4 := by rw [← Subgroup.orderOf_coe]; exact hf1o
  have hp : IsPGroup 2 (Subgroup.zpowers f1S) := by
    refine IsPGroup.of_card (n := 2) ?_
    rw [Nat.card_zpowers, hf1S]; norm_num
  obtain ⟨s, hs⟩ := exists_conj_into_of_two_part H h2 f1S hp
  set f2 : Gmat := (s : Gmat)⁻¹ * f1 * s with hf2def
  have hf2 : f2 ∈ Cw := hs
  have hf2o : orderOf f2 = 4 := by
    have := MulEquiv.orderOf_eq (MulAut.conj (s : Gmat)⁻¹) f1
    have e : (MulAut.conj (s : Gmat)⁻¹) f1 = f2 := by
      simp only [MulAut.conj_apply, hf2def, inv_inv]
    rw [e, hf1o] at this
    exact this
  have hf2sq : IsConj (f1 ^ 2) (f2 ^ 2) := by
    refine isConj_iff.2 ⟨(s : Gmat)⁻¹, ?_⟩
    have e : f2 = (s : Gmat)⁻¹ * f1 * ((s : Gmat)⁻¹)⁻¹ := by rw [hf2def, inv_inv]
    rw [e]
    exact (conj_pow (a := (s : Gmat)⁻¹) (b := f1) (i := 2)).symm
  have hxt : IsConj xGmat (f2 ^ 2) := by
    rcases hsq f2 hf2 hf2o with h | h
    · exact hw.symm.trans h
    · exact hv.symm.trans h
  have h1 : IsConj tGmat (f2 ^ 2) := hconj.trans (hf1sq.trans hf2sq)
  have h2' : IsConj tGmat xGmat := h1.trans hxt.symm
  exact hnot h2'

end CFSG.LeanEval.Ore.M.C5B
