module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.Pair19
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Facts2
public import LeanEval.Ore.Sporadic.MLoc.CgenP19
public import LeanEval.Ore.Sporadic.MLoc.BigPairC
public import LeanEval.Ore.Sporadic.MLoc.ResidualB
public import LeanEval.Ore.Sporadic.MLoc.ExclPrimes
public import Mathlib.Tactic.Group

/-!
# `G19Inputs Gmat`

For `y` of order `19` in the Monster model: every involution commuting with `y` is `2A`
(`19 ∤ |C(2B)|`), so after conjugation `s = tGmat`, and `|C(s) ∩ C(y)| = |C_{C(t)}(y)| ≤ 76` from
the `B`-level bound `|C_B(19)| ≤ 38`; `2A` products have order `≤ 6`; and every order-19 element
is conjugate into `<X ^ 20>`, which commutes with the involution `X ^ 19`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open scoped Pointwise

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.Open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P19

/-- any two elements of prime order `p` with `p² ∤ |G|` are conjugate up to a power -/
theorem exists_conj_pow_of_prime {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hpp : ¬ p ^ 2 ∣ Nat.card G) {y y0 : G} (hy : orderOf y = p) (hy0 : orderOf y0 = p) :
    ∃ g : G, ∃ k : ℕ, g * y0 ^ k * g⁻¹ = y := by
  have hf : (Nat.card G).factorization p = 1 := by
    have h1 : 1 ≤ (Nat.card G).factorization p := by
      have : p ∣ Nat.card G := hy ▸ orderOf_dvd_natCard y
      exact (Nat.Prime.dvd_iff_one_le_factorization Fact.out Nat.card_pos.ne').1 this
    by_contra h
    apply hpp
    have : 2 ≤ (Nat.card G).factorization p := by omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization Fact.out Nat.card_pos.ne').2 this
  have hc : ∀ z : G, orderOf z = p → Nat.card (Subgroup.zpowers z) = p ^ (Nat.card G).factorization p := by
    intro z hz; rw [Nat.card_zpowers, hz, hf, pow_one]
  let P : Sylow p G := Sylow.ofCard (Subgroup.zpowers y) (hc y hy)
  let P0 : Sylow p G := Sylow.ofCard (Subgroup.zpowers y0) (hc y0 hy0)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P0 P
  have hyP : y ∈ (P : Subgroup G) := Subgroup.mem_zpowers y
  rw [← hg, Sylow.smul_def] at hyP
  have hyP' : y ∈ MulAut.conj g • (P0 : Subgroup G) := hyP
  rw [Subgroup.mem_smul_pointwise_iff_exists] at hyP'
  obtain ⟨s, hs, hsy⟩ := hyP'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (show s ∈ Subgroup.zpowers y0 from hs)
  refine ⟨g, (k % (p : ℤ)).toNat, ?_⟩
  have hpos : (0 : ℤ) ≤ k % (p : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have : y0 ^ (k % (p : ℤ)).toNat = s := by
    have hm := zpow_mod_orderOf y0 k
    rw [hy0] at hm
    rw [← zpow_natCast, Int.toNat_of_nonneg hpos, ← hk]
    exact hm
  rw [this, ← hsy]
  simp [MulAut.smul_def]

/-- an involution commuting with an element of order `19` is a `2A`-involution -/
theorem isConj_tGmat_of_comm {s y : Gmat} (hs : orderOf s = 2) (hy : orderOf y = 19)
    (h : s * y = y * s) : IsConj tGmat s := by
  rcases CFSG.Monster.Existence.Census.generated_group_two_involution_classes s hs with h' | h'
  · exact absurd h (not_commute_twoB_order19 h' hy)
  · exact h'

/-- `|C(s) ∩ C(y)| ≤ 76` for a `2A`-involution `s` commuting with `y` of order `19`,
from the `B`-level bound `|C_B(19)| ≤ 38`. -/
theorem card_inf_cent_le_gen
    [Finite NativeSporadic.B] {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ s : NativeSporadic.B, orderOf s = p →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ N)
    {s y : Gmat} (hs : IsConj tGmat s) (hy : orderOf y = p) (h : s * y = y * s) :
    Nat.card (Subgroup.centralizer {s} ⊓ Subgroup.centralizer {y} : Subgroup Gmat) ≤ 2 * N := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨c, rfl⟩ := isConj_iff.1 hs
  have hyt : (c⁻¹ * y * c) * tGmat = tGmat * (c⁻¹ * y * c) := by
    calc (c⁻¹ * y * c) * tGmat = c⁻¹ * (y * (c * tGmat * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * tGmat * c⁻¹) * y) * c := by rw [h]
      _ = tGmat * (c⁻¹ * y * c) := by group
  let y'' : ↥(cent tGmat) := ⟨c⁻¹ * y * c, Subgroup.mem_centralizer_singleton_iff.2 hyt⟩
  have hy'' : orderOf y'' = p := by
    rw [Subgroup.orderOf_mk, ← hy]
    exact (isConj_iff.2 ⟨c⁻¹, by rw [inv_inv]⟩ : IsConj y (c⁻¹ * y * c)).orderOf_eq.symm
  have hZ := hZ_of_B (p := p) (N := N) hp hp2 hB y'' hy''
  have h1 : ∀ g : ↥(Subgroup.centralizer {c * tGmat * c⁻¹} ⊓ Subgroup.centralizer {y} :
      Subgroup Gmat), (c⁻¹ * g.1 * c) * tGmat = tGmat * (c⁻¹ * g.1 * c) := by
    intro g
    have hg := (Subgroup.mem_inf.1 g.2).1
    rw [Subgroup.mem_centralizer_singleton_iff] at hg
    calc (c⁻¹ * g.1 * c) * tGmat = c⁻¹ * (g.1 * (c * tGmat * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * tGmat * c⁻¹) * g.1) * c := by rw [hg]
      _ = tGmat * (c⁻¹ * g.1 * c) := by group
  have h2 : ∀ g : ↥(Subgroup.centralizer {c * tGmat * c⁻¹} ⊓ Subgroup.centralizer {y} :
      Subgroup Gmat), (⟨c⁻¹ * g.1 * c, Subgroup.mem_centralizer_singleton_iff.2 (h1 g)⟩ :
        ↥(cent tGmat)) * y'' = y'' * ⟨c⁻¹ * g.1 * c, Subgroup.mem_centralizer_singleton_iff.2 (h1 g)⟩ := by
    intro g
    have hg := (Subgroup.mem_inf.1 g.2).2
    rw [Subgroup.mem_centralizer_singleton_iff] at hg
    apply Subtype.ext
    show (c⁻¹ * g.1 * c) * (c⁻¹ * y * c) = (c⁻¹ * y * c) * (c⁻¹ * g.1 * c)
    calc (c⁻¹ * g.1 * c) * (c⁻¹ * y * c) = c⁻¹ * (g.1 * y) * c := by group
      _ = c⁻¹ * (y * g.1) * c := by rw [hg]
      _ = (c⁻¹ * y * c) * (c⁻¹ * g.1 * c) := by group
  have key : Nat.card ↥(Subgroup.centralizer {c * tGmat * c⁻¹} ⊓ Subgroup.centralizer {y} :
      Subgroup Gmat) ≤ Nat.card ↥(Subgroup.centralizer ({y''} : Set ↥(cent tGmat))) := by
    refine Nat.card_le_card_of_injective
      (fun g => ⟨⟨c⁻¹ * g.1 * c, Subgroup.mem_centralizer_singleton_iff.2 (h1 g)⟩,
        Subgroup.mem_centralizer_singleton_iff.2 (h2 g)⟩) ?_
    intro a b hab
    have h3 : c⁻¹ * a.1 * c = c⁻¹ * b.1 * c := congrArg (fun z => z.1.1) hab
    exact Subtype.ext (by simpa using h3)
  omega

theorem card_inf_cent_le
    [Finite NativeSporadic.B]
    (hB : ∀ s : NativeSporadic.B, orderOf s = 19 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 38)
    {s y : Gmat} (hs : IsConj tGmat s) (hy : orderOf y = 19) (h : s * y = y * s) :
    Nat.card (Subgroup.centralizer {s} ⊓ Subgroup.centralizer {y} : Subgroup Gmat) ≤ 76 :=
  (card_inf_cent_le_gen (by norm_num) (by norm_num) hB hs hy h).trans (by omega)

theorem not_dvd_sq_Gmat19 : ¬ 19 ^ 2 ∣ Nat.card Gmat := by
  rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
  norm_num [monsterOrder]

/-- every order-`19` element commutes with some involution -/
theorem exists_invol_comm {y : Gmat} (hy : orderOf y = 19) :
    ∃ s : Gmat, orderOf s = 2 ∧ s * y = y * s := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hy0o : orderOf (X ^ 20) = 19 := by
    apply orderOf_eq_prime
    · rw [← pow_mul, show 20 * 19 = 38 * 10 by norm_num, pow_mul, X_pow, one_pow]
    · intro h
      apply X_sq_ne_one
      have h40 : X ^ 40 = 1 := by rw [show 40 = 20 * 2 by norm_num, pow_mul, h, one_pow]
      have : X ^ 40 = X ^ 2 * X ^ 38 := by rw [← pow_add]
      rw [this, X_pow, mul_one] at h40
      exact h40
  have hu : orderOf (X ^ 19) = 2 := by
    apply orderOf_eq_prime
    · rw [← pow_mul, show 19 * 2 = 38 by norm_num, X_pow]
    · exact X_half_ne_one
  obtain ⟨g, k, hk⟩ := exists_conj_pow_of_prime (not_dvd_sq_Gmat19) hy hy0o
  refine ⟨g * X ^ 19 * g⁻¹, ?_, ?_⟩
  · rw [← hu]
    exact (isConj_iff.2 ⟨g, rfl⟩ : IsConj (X ^ 19) (g * X ^ 19 * g⁻¹)).orderOf_eq.symm
  · rw [← hk]
    have hc : X ^ 19 * (X ^ 20) ^ k = (X ^ 20) ^ k * X ^ 19 := by
      rw [← pow_mul, ← pow_add, ← pow_add, add_comm]
    calc g * X ^ 19 * g⁻¹ * (g * (X ^ 20) ^ k * g⁻¹) = g * (X ^ 19 * (X ^ 20) ^ k) * g⁻¹ := by group
      _ = g * ((X ^ 20) ^ k * X ^ 19) * g⁻¹ := by rw [hc]
      _ = _ := by group

/-- **`G19Inputs Gmat`** -/
theorem g19Inputs_Gmat : G19Inputs Gmat := by
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  refine ⟨not_dvd_sq_Gmat19, fun {y} hy => ⟨?_, ?_, exists_invol_comm hy⟩⟩
  · intro s hs hc
    exact card_inf_cent_le CFSG.LeanEval.Ore.B19_card_centralizer_le_all
      (isConj_tGmat_of_comm hs hy hc) hy hc |>.trans (by omega)
  · intro s t hs hc hst
    have h2A := isConj_tGmat_of_comm hs hy hc
    exact two_A_product_le_six s t h2A (h2A.trans hst)

end CFSG.LeanEval.Ore.M.BigPair
