module

public import LeanEval.Ore.Sporadic.BD.P3A.Arith
public import LeanEval.Ore.Sporadic.BD.P3A.ShatMain

/-!
# P3A: the exact order `|C(s)| = 3 |Q| = 387370509926400` of a 3A centraliser
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem card_centralizer_eq_three_mul {t : G} (ht : orderOf t = 3) (Q : Subgroup G)
    (hQC : ∀ q ∈ Q, t * q = q * t) (htn : t ∉ Q)
    (hdec : ∀ g ∈ centralizer ({t} : Set G), ∃ k : ℕ, ∃ q ∈ Q, g = t ^ k * q) :
    Nat.card (centralizer ({t} : Set G)) = 3 * Nat.card Q := by
  have ht3 : t ^ 3 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  have ht2 := sq_not_mem ht Q htn
  have hmem : ∀ (i : ℕ) (q : Q), t ^ i * (q : G) ∈ centralizer ({t} : Set G) := by
    intro i q
    rw [mem_centralizer_singleton_iff]
    have h1 : t * t ^ i = t ^ i * t := (Commute.self_pow t _).eq
    calc t ^ i * (q : G) * t = t ^ i * ((q : G) * t) := by rw [mul_assoc]
      _ = t ^ i * (t * (q : G)) := by rw [← hQC q q.2]
      _ = t * (t ^ i * (q : G)) := by rw [← mul_assoc, ← h1, mul_assoc]
  let f : Fin 3 × Q → centralizer ({t} : Set G) := fun x => ⟨t ^ (x.1 : ℕ) * (x.2 : G), hmem x.1 x.2⟩
  have key : ∀ (a b : ℕ) (q q' : Q), a < 3 → b < 3 → a ≤ b →
      t ^ a * (q : G) = t ^ b * (q' : G) → a = b := by
    intro a b q q' ha hb hab h
    by_contra hne
    have hd : t ^ (b - a) = (q : G) * (q' : G)⁻¹ := by
      have e : t ^ b = t ^ a * t ^ (b - a) := by rw [← pow_add]; congr 1; omega
      have h2 : t ^ a * (q : G) = t ^ a * (t ^ (b - a) * (q' : G)) := by rw [h, e, mul_assoc]
      have h3 := mul_left_cancel h2
      rw [eq_mul_inv_iff_mul_eq]; exact h3.symm
    have hQm : t ^ (b - a) ∈ Q := by rw [hd]; exact Q.mul_mem q.2 (Q.inv_mem q'.2)
    have : b - a = 1 ∨ b - a = 2 := by omega
    rcases this with h1 | h1
    · rw [h1, pow_one] at hQm; exact htn hQm
    · rw [h1] at hQm; exact ht2 hQm
  have hinj : Function.Injective f := by
    rintro ⟨i, q⟩ ⟨j, q'⟩ h
    have h' : t ^ (i : ℕ) * (q : G) = t ^ (j : ℕ) * (q' : G) := congrArg Subtype.val h
    have hij : (i : ℕ) = j := by
      rcases le_total (i : ℕ) j with hle | hle
      · exact key _ _ q q' i.2 j.2 hle h'
      · exact (key _ _ q' q j.2 i.2 hle h'.symm).symm
    have hij' : i = j := Fin.ext hij
    subst hij'
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h'))
  have hsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    obtain ⟨k, q, hq, rfl⟩ := hdec g hg
    refine ⟨(⟨k % 3, Nat.mod_lt _ (by norm_num)⟩, ⟨q, hq⟩), Subtype.ext ?_⟩
    show t ^ (k % 3) * q = t ^ k * q
    conv_rhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, ht3, one_pow, mul_one]
  have := Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at this
  exact this.symm

end CFSG.LeanEval.Ore.P3A

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Blueprint
  CFSG.Monster.GMS CFSG.Monster.Existence

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem card_centralizer_shat {v w : CVert} (hw : w ∈ sphereThree v) :
    Nat.card (Subgroup.centralizer ({clabelS v * clabelS w} : Set Shat)) = 387370509926400 := by
  obtain ⟨hs, hv, hQ, hdec⟩ := tabBThree_decomp hw
  have hQc := (native_order_three_common_neighbors_exact_3510.1 v w hw).2.2.2.2.2
  have hsn : clabelS v * clabelS w ∉ vStab v ⊓ vStab w := by
    intro hm
    have hc := ((hQ _ hm).1).eq
    have hv' : clabelS v * (clabelS v * clabelS w) * (clabelS v)⁻¹ = (clabelS v * clabelS w)⁻¹ := hv
    have h3 : (clabelS v * clabelS w) = (clabelS v * clabelS w)⁻¹ := by
      have : (clabelS v * clabelS w) * clabelS v = clabelS v * (clabelS v * clabelS w) := hc
      rw [← hv', ← this]; group
    have h2 : (clabelS v * clabelS w) ^ 2 = 1 := by
      rw [pow_two]; nth_rewrite 2 [h3]; exact mul_inv_cancel _
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hs] at this; omega
  rw [CFSG.LeanEval.Ore.P3A.card_centralizer_eq_three_mul hs (vStab v ⊓ vStab w)
    (fun q hq => ((hQ q hq).2).symm.eq) hsn hdec, hQc]

/-- `|C(s)| = 3 · 2 · |Fi22|` for an order-3 element of `B` inverted by a 2A involution. -/
theorem card_centralizer_of_invA (s : NativeSporadic.B) (hs : orderOf s = 3)
    (h : ∃ d : NativeSporadic.B, BabyInv 0 d ∧ d * s * d⁻¹ = s⁻¹) :
    Nat.card (Subgroup.centralizer ({s} : Set NativeSporadic.B)) = 387370509926400 := by
  obtain ⟨d, hd, hinv⟩ := h
  obtain ⟨v, w, hw, hvw⟩ := tabBThree_typeThree_of_inverted hs hd hinv
  rw [← tabBThree_card_centralizer_babyToShat, hvw]
  exact card_centralizer_shat hw

end CFSG.HardMathSupport.Dickson.I271
