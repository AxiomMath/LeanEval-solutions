module

public import LeanEval.Ore.Sporadic.M3B.L3B.Order81
public import LeanEval.Ore.Sporadic.M3B.L3B.Decomp
public import LeanEval.Ore.Sporadic.M3B.SylowFus
public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.ThreeRoot

/-!
# H_Excl′, pieces `X81` and `X9` (modulo `X3root`)

* `x81_of`: if every order-3 element of `Gmat` is 3A, 3C or 3B (`X3root`) and `C(tbw) = H0`, then an
  element without a good root has order not divisible by `81`.
* `x9_of`: likewise for order `9`, given the even-centraliser fact `h9even` for `H0`.
-/

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.AGLEmbedding.Norton.MON5_7 CFSG.LeanEval.Ore.M3B
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- every element of order 3 is in 3A, 3C or 3B -/
def X3rootP : Prop := ∀ y : Gmat, orderOf y = 3 → IsConj t3A y ∨ IsConj t3C y ∨ IsConj tbw y

/-- an order-3 power of a rootless element is conjugate to `tbw` -/
theorem root3_conj_tbw (hX3 : X3rootP) {g : Gmat} (hgr : ¬ GoodRoot g) {y : Gmat}
    (hy : y ∈ Subgroup.zpowers g) (hy3 : orderOf y = 3) : IsConj tbw y := by
  rcases hX3 y hy3 with h | h | h
  · exact absurd ⟨y, hy, by rintro rfl; simp at hy3, Or.inl h⟩ hgr
  · exact absurd ⟨y, hy, by rintro rfl; simp at hy3, Or.inr (Or.inl h)⟩ hgr
  · exact h

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- **X81** -/
theorem x81_of (hX3 : X3rootP) (hC : Subgroup.centralizer ({tbw} : Set Gmat) = H0)
    (hker : rhoH0.ker = QQ.subgroupOf H0) (hcard3 : (Nat.card rhoH0.range).factorization 3 = 7) :
    ∀ g : Gmat, ¬ GoodRoot g → ¬ 81 ∣ orderOf g := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro g hgr h81
  have hg0 : 0 < orderOf g := orderOf_pos g
  have h3 : 3 ∣ orderOf g := (by norm_num : (3 : ℕ) ∣ 81).trans h81
  -- `o = 3^a · n` with `3 ∤ n`
  obtain ⟨a, n, hn, hon⟩ := Nat.exists_eq_pow_mul_and_not_dvd hg0.ne' 3 (by norm_num)
  have ha4 : 4 ≤ a := by
    by_contra hlt
    push Not at hlt
    have : orderOf g ∣ 3 ^ 3 * n := by
      rw [hon]; exact mul_dvd_mul_right (pow_dvd_pow 3 (by omega)) n
    have h81' : 81 ∣ 3 ^ 3 * n := h81.trans this
    have : 3 ∣ n := by omega
    exact hn this
  have hcop : Nat.Coprime (3 ^ a) n := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd
    Nat.prime_three).2 hn)
  obtain ⟨g₃, g₂, hgeq, hc, hm3, hm2, ho3, ho2⟩ := decomp_coprime hcop hon
    (by positivity) (Nat.pos_of_ne_zero (by rintro rfl; simp at hon; omega))
  -- an order-3 power of `g₃`
  have hroot : orderOf (g₃ ^ (3 ^ (a - 1))) = 3 := by
    have := orderOf_pow_orderOf_div (x := g₃) (n := 3) (by rw [ho3]; positivity) (by
      rw [ho3]; exact dvd_pow_self 3 (by omega))
    rw [ho3] at this
    have e : 3 ^ a / 3 = 3 ^ (a - 1) := by
      rw [show a = (a - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]; simp
    rwa [e] at this
  have hzg : g₃ ^ (3 ^ (a - 1)) ∈ Subgroup.zpowers g := by
    exact Subgroup.pow_mem _ hm3 _
  obtain ⟨c, hc'⟩ := isConj_iff.mp (root3_conj_tbw hX3 hgr hzg hroot)
  set y := g₃ ^ (3 ^ (a - 1)) with hy
  have hcom : g₃ * y = y * g₃ := (Commute.self_pow g₃ _).eq
  have hmem : c⁻¹ * g₃ * c ∈ Subgroup.centralizer ({tbw} : Set Gmat) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have e : tbw = c⁻¹ * y * c := by rw [← hc']; group
    rw [e]
    calc c⁻¹ * g₃ * c * (c⁻¹ * y * c) = c⁻¹ * (g₃ * y) * c := by group
      _ = c⁻¹ * (y * g₃) * c := by rw [hcom]
      _ = c⁻¹ * y * c * (c⁻¹ * g₃ * c) := by group
  rw [hC] at hmem
  have hord : orderOf (c⁻¹ * g₃ * c) = 3 ^ a := by rw [M3B.orderOf_conj_eq, ho3]
  exact h81_of hker hcard3 _ hmem ⟨a, hord⟩ (by
    rw [hord]; calc 81 = 3 ^ 4 := by norm_num
      _ ∣ 3 ^ a := pow_dvd_pow 3 ha4)

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- **X9** -/
theorem x9_of (hX3 : X3rootP) (hC : Subgroup.centralizer ({tbw} : Set Gmat) = H0)
    (h9even : ∀ g ∈ H0, orderOf g = 9 → g ^ 3 ∈ Subgroup.zpowers tbw →
      ∃ x : Gmat, orderOf x = 2 ∧ x * g = g * x) :
    ∀ g : Gmat, NoInvol g → ¬ GoodRoot g → orderOf g ≠ 9 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro g hno hgr ho9
  have hy3 : orderOf (g ^ 3) = 3 := by
    have := orderOf_pow_orderOf_div (x := g) (n := 3) (by rw [ho9]; norm_num) (by rw [ho9]; norm_num)
    rwa [ho9] at this
  obtain ⟨c, hc⟩ := isConj_iff.mp (root3_conj_tbw hX3 hgr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) 3) hy3)
  -- `c tbw c⁻¹ = g^3`
  have e : tbw = c⁻¹ * g ^ 3 * c := by rw [← hc]; group
  have hmem : c⁻¹ * g * c ∈ H0 := by
    rw [← hC, Subgroup.mem_centralizer_singleton_iff, e]
    calc c⁻¹ * g * c * (c⁻¹ * g ^ 3 * c) = c⁻¹ * (g * g ^ 3) * c := by group
      _ = c⁻¹ * (g ^ 3 * g) * c := by rw [(Commute.self_pow g 3).eq]
      _ = c⁻¹ * g ^ 3 * c * (c⁻¹ * g * c) := by group
  have hord : orderOf (c⁻¹ * g * c) = 9 := by rw [M3B.orderOf_conj_eq, ho9]
  have hp : (c⁻¹ * g * c) ^ 3 ∈ Subgroup.zpowers tbw := by
    have : (c⁻¹ * g * c) ^ 3 = tbw := by rw [e, conj_pow_inv]
    rw [this]; exact Subgroup.mem_zpowers tbw
  obtain ⟨x, hx2, hxg⟩ := h9even _ hmem hord hp
  refine hno (c * x * c⁻¹) ?_ ?_
  · rw [← hx2]; exact orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective x
  · calc c * x * c⁻¹ * g = c * (x * (c⁻¹ * g * c)) * c⁻¹ := by group
      _ = c * ((c⁻¹ * g * c) * x) * c⁻¹ := by rw [hxg]
      _ = g * (c * x * c⁻¹) := by group

/-- **X3root**, modulo 3B uniqueness: order-3 elements inverted by a 2A involution are 3A or 3C
(`inverted3_cases`, `is3C_conj`); the others are conjugate to `tbw` by the leaf `h3B`. -/
theorem x3root_of (h3B : ∀ y : Gmat, orderOf y = 3 → ¬ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.InvertedByTwoA y → IsConj tbw y) :
    X3rootP := by
  intro y hy3
  by_cases hI : CFSG.HardMathSupport.Timmesfeld.SporadicBalance.InvertedByTwoA y
  · rcases Uniq.inverted3_cases hy3 hI with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (is3C_conj ⟨y, h⟩ h))
  · exact Or.inr (Or.inr (h3B y hy3 hI))

end CFSG.LeanEval.Ore.M
