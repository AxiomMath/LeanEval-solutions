module

public import LeanEval.Ore.Sporadic.M3B.L3B.Reduce2A
public import LeanEval.Ore.Sporadic.M3B.L3B.TwoB
public import LeanEval.Ore.Sporadic.M3B.L3B.CentQ
public import LeanEval.Ore.Sporadic.M3B.L3B.CentralInv

/-!
# L3B piece 2b: `5 ∤ o(g)`

Let `y = g^(o/5)`.  If `mfix ρ(y) = 4`, a Sylow-5 lift (`lift_conj` in `Q⟨y⟩`) makes `y` conjugate to
a power of the 5A element `aH0`, so `g` has a good root.  If `mfix ρ(y) = 0`, `C_Q(y) = Z`
(`cent_Q_le_Z`) gives a central involution `x` of `C_{H0}(y)` lifting `-1` (`central_inv`); it commutes
with `g`, is of type 2B, and so gives an `HmatG`-conjugate of `g`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned Module UPure CFSG.LeanEval.Ore.M CFSG.Monster.Existence

/-- If `ker ρ = Q ∩ H0` then every element of the kernel has order dividing `3^13`. -/
theorem ker_h3 (hker : rhoH0.ker = QQ.subgroupOf H0) :
    ∀ q ∈ rhoH0.ker, orderOf q ∣ 3 ^ 13 := by
  intro q hq
  rw [hker] at hq
  have := orderOf_dvd_of_QQ (Subgroup.mem_subgroupOf.mp hq)
  rwa [Subgroup.orderOf_coe] at this

/-- A prime `p ∤ 3^13` does not divide the order of a subgroup all of whose elements have order
dividing `3^13`. -/
theorem ker_not_dvd {H : Type*} [Group H] [Finite H] (K : Subgroup H)
    (h3 : ∀ q ∈ K, orderOf q ∣ 3 ^ 13) {p : ℕ} (hp : p.Prime) (hp3 : ¬ p ∣ 3 ^ 13) :
    ¬ p ∣ Nat.card K := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro h5
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' p h5
  have h := h3 q q.2
  rw [Subgroup.orderOf_coe, hq] at h
  exact hp3 h

/-- The centre `⟨tbw⟩` of `H0` has exponent `3` and is central. -/
theorem Z_props :
    (∀ z ∈ (Subgroup.zpowers tbw).subgroupOf H0, z ^ 3 = 1) ∧
    (∀ z ∈ (Subgroup.zpowers tbw).subgroupOf H0, ∀ h : H0, z * h = h * z) := by
  have h3 : tbw ^ 3 = 1 := by
    rw [← tbCommData.orderOf_z]; exact pow_orderOf_eq_one _
  constructor
  · intro z hz
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.mem_subgroupOf.mp hz)
    apply Subtype.ext
    show (z : Gmat) ^ 3 = 1
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h3, one_zpow]
  · intro z hz h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.mem_subgroupOf.mp hz)
    apply Subtype.ext
    show (z : Gmat) * h = h * z
    have hc : Commute (h : Gmat) tbw := (Subgroup.mem_centralizer_singleton_iff.mp h.2.2)
    rw [← hk]
    exact (hc.zpow_right k).eq.symm

/-- the elements of `H0` powering `g` -/
theorem pow_mem_H0 {g : Gmat} (hg : g ∈ H0) (n : ℕ) : g ^ n ∈ H0 := H0.pow_mem hg n

-- raised heartbeat budget: elaboration of large literal certificate data / big `simp`/`decide` normalisation
set_option maxHeartbeats 1000000 in
/-- `5 ∤ o(g)` for `g ∈ H0` without a good root, none of whose centralising 2B involutions exist. -/
theorem not_five_dvd_gen (hker : rhoH0.ker = QQ.subgroupOf H0)
    (h2B : ∀ x : H0, orderOf x = 2 → mfix (rhoH0 x) ≠ 8 → IsConj xGmat (x : Gmat))
    (zH0 : H0) (hz2 : orderOf zH0 = 2) (hzρ : rhoH0 zH0 = -1)
    (aH0 : H0) (haA : IsConj t5A (aH0 : Gmat)) (haH : orderOf aH0 = 5)
    (hcls5 : ∀ A ∈ rhoH0.range, orderOf A = 5 → mfix A = 0 ∨
      (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 aH0 * h⁻¹))
    {g : Gmat} (hg : g ∈ H0) (hgr : ¬ GoodRoot g)
    (hbad : ∀ x : Gmat, IsConj xGmat x → x * g = g * x → False) : ¬ 5 ∣ orderOf g := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro h5
  have hp5 : (5 : ℕ).Prime := by norm_num
  have h3 := ker_h3 hker
  haveI : (rhoH0.ker).Normal := MonoidHom.normal_ker rhoH0
  obtain ⟨hyg, hyo, hy1⟩ := root_spec hp5 h5
  set y : Gmat := g ^ (orderOf g / 5) with hy
  have hyH : y ∈ H0 := pow_mem_H0 hg _
  set yH : H0 := ⟨y, hyH⟩ with hyHdef
  have hyHo : orderOf yH = 5 := by rw [hyHdef, Subgroup.orderOf_mk]; exact hyo
  have hN5 : ¬ 5 ∣ Nat.card rhoH0.ker := ker_not_dvd rhoH0.ker h3 hp5 (by norm_num)
  have hρo : orderOf (rhoH0 yH) = 5 := by
    apply orderOf_eq_prime
    · rw [← map_pow, ← hyHo, pow_orderOf_eq_one, map_one]
    · intro h1
      have := h3 yH h1
      rw [hyHo] at this
      have : (5 : ℕ) ∣ 3 ^ 13 := this
      omega
  rcases hcls5 _ ⟨yH, rfl⟩ hρo with h0 | ⟨-, r, ⟨h₁, rfl⟩, hA⟩
  · -- `mfix = 0`: a central involution of `C_{H0}(y)` commutes with `g`
    obtain ⟨x, hxo, hρx, hxc⟩ := central_inv (H := H0) rhoH0 h3 (y := yH) (zH := zH0) hyHo hz2
      (fun h => by rw [hzρ]; simp) ((Subgroup.zpowers tbw).subgroupOf H0) Z_props.1 Z_props.2
      (fun q hq hqc => by
        refine Subgroup.mem_subgroupOf.mpr (cent_Q_le_Z (y := yH) h0 ?_ ?_)
        · have := hq; rw [hker] at this; exact Subgroup.mem_subgroupOf.mp this
        · exact congrArg Subtype.val hqc)
    set gH : H0 := ⟨g, hg⟩ with hgH
    have hgy : gH * yH = yH * gH := by
      apply Subtype.ext
      show g * y = y * g
      exact (Commute.self_pow g _).eq
    have hxg := hxc gH hgy
    have hx2 : IsConj xGmat (x : Gmat) := h2B x hxo (by rw [hρx, hzρ, mfix_neg_one]; norm_num)
    exact hbad _ hx2 (by
      have := congrArg Subtype.val hxg
      exact this.symm)
  · -- `mfix = 4`: `y` is conjugate to a power of `aH0`
    set a' : H0 := h₁ * aH0 * h₁⁻¹ with ha'
    have hρa : rhoH0 a' = rhoH0 yH := by rw [ha', map_mul, map_mul, map_inv, hA]
    have ha'o : orderOf a' = 5 := by
      rw [ha', ← haH]; exact orderOf_injective (MulAut.conj h₁).toMonoidHom
        (MulAut.conj h₁).injective aH0
    have hker' : a' * yH⁻¹ ∈ rhoH0.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hρa]; exact mul_inv_cancel _
    obtain ⟨h', -, k, hk, hhk⟩ := lift_conj hp5 hN5 hyHo ha'o hker'
    refine hgr ⟨y ^ k, Subgroup.zpow_mem _ hyg k, ?_, Or.inr (Or.inr (Or.inl ?_))⟩
    · intro h1
      have : (yH ^ k : H0) = 1 := Subtype.ext (by simpa using h1)
      rw [orderOf_dvd_iff_zpow_eq_one.symm, hyHo] at this
      exact hk (by exact_mod_cast this)
    · have e1 : IsConj (aH0 : Gmat) (a' : Gmat) := isConj_iff.2 ⟨h₁, by rw [ha']; simp⟩
      have e2 : IsConj (a' : Gmat) ((yH ^ k : H0) : Gmat) :=
        isConj_iff.2 ⟨h', by exact congrArg Subtype.val hhk⟩
      exact haA.trans (e1.trans (by simpa using e2))

/-- **L3B piece 2b.** `5 ∤ o(g)`. -/
theorem not_five_dvd (hker : rhoH0.ker = QQ.subgroupOf H0)
    (h2B : ∀ x : H0, orderOf x = 2 → mfix (rhoH0 x) ≠ 8 → IsConj xGmat (x : Gmat))
    (zH0 : H0) (hz2 : orderOf zH0 = 2) (hzρ : rhoH0 zH0 = -1)
    (aH0 : H0) (haA : IsConj t5A (aH0 : Gmat)) (haH : orderOf aH0 = 5)
    (hcls5 : ∀ A ∈ rhoH0.range, orderOf A = 5 → mfix A = 0 ∨
      (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 aH0 * h⁻¹))
    {g t' : Gmat} (h : L3BPair g t') : ¬ 5 ∣ orderOf g :=
  not_five_dvd_gen hker h2B zH0 hz2 hzρ aH0 haA haH hcls5 h.hg h.hgr (fun x hx hxg => by
    obtain ⟨c, hc⟩ := noHmat_false (g := g) hx hxg
    exact h.hnH c hc)

end CFSG.LeanEval.Ore.M3B
