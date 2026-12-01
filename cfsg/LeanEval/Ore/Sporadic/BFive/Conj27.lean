module

public import LeanEval.Ore.Sporadic.BFive.Lift50
public import LeanEval.Ore.Sporadic.BFive.Conj27Gen
public import LeanEval.Ore.Sporadic.BFive.Conj27No3A
public import LeanEval.Ore.Sporadic.BD.B3BP.HC
public import LeanEval.Ore.Sporadic.BD.B3BP.S9
public import LeanEval.Ore.Sporadic.BD.B3BP.Not3A

/-!
# The Baby Monster has a single class of elements of order 27, and the lift to `C(tGmat)`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BM

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint

theorem comm_of_pow_inv {H : Type*} [Group H] {a b : H} (h : a ^ 9 = b⁻¹) : b * a = a * b := by
  have hc : Commute a (b⁻¹) := by rw [← h]; exact (Commute.refl a).pow_right 9
  have e : a * b⁻¹ = b⁻¹ * a := hc.eq
  calc b * a = b * (a * b⁻¹) * b := by group
    _ = b * (b⁻¹ * a) * b := by rw [e]
    _ = a * b := by group

open CFSG.LeanEval.Ore.BD.B3B in
/-- an element of order 27 is conjugate to one of `C(t)` with ninth power `t⁻¹` (`t = D0.t`, a `3B`
element): `s ^ 9` is not `3A` (no ninth roots of `3A` elements) hence conjugate to `t`, `t⁻¹`. -/
theorem order27_normalize {s : NativeSporadic.B} (hs : orderOf s = 27) :
    ∃ c : NativeSporadic.B, c * s * c⁻¹ ∈ (CFSG.LeanEval.Ore.BD.B3B.D0).Act ∧
      (c * s * c⁻¹) ^ 9 = (CFSG.LeanEval.Ore.BD.B3B.D0).t⁻¹ := by
  have hx3 : orderOf (s ^ 9) = 3 := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [hs]; norm_num), hs]
  have hnot : ¬ InvA' (s ^ 9) := fun h =>
    CFSG.HardMathSupport.Dickson.I271.B_no_ninth_root_invA hx3 h s rfl
  have hl := hlink_B_le D0.t D0.orderOf_t hC_D0
  have hx : IsConj D0.t (s ^ 9) := hl _ hx3 hnot
  have hnot' : ¬ InvA' D0.t⁻¹ := by
    rintro ⟨v, hv, e⟩
    refine not_invA'_D0 ⟨v, hv, ?_⟩
    rw [show v * D0.t * v⁻¹ = (v * D0.t⁻¹ * v⁻¹)⁻¹ by group, e]; simp
  have hti : IsConj D0.t D0.t⁻¹ := hl _ (by rw [orderOf_inv]; exact D0.orderOf_t) hnot'
  obtain ⟨c, hc⟩ := isConj_iff.1 (hx.symm.trans hti)
  refine ⟨c, ?_, by rw [conj_pow, hc]⟩
  obtain ⟨hD, -⟩ := CFSG.LeanEval.Ore.B3B.Setup.mk' D0 hC_D0 CFSG.LeanEval.Ore.B3B.S_card_ge
  rw [hD.mem_C, Subgroup.mem_centralizer_singleton_iff]
  have h9 : (c * s * c⁻¹) ^ 9 = D0.t⁻¹ := by rw [conj_pow, hc]
  have hh := comm_of_pow_inv (a := c * s * c⁻¹) (b := D0.t) h9
  exact hh.symm

/-- CTblLib: all elements of order 27 of the Baby Monster are conjugate (class 27A).
Proof: normalise `s ^ 9 = t⁻¹` for the `3B` element `t`; then the finite model computation in
`C(t)/⟨t⟩ = V ⋊ S` (`BFive/Conj27Gen.lean`, `Conj27Mod.lean`). -/
theorem B_order27_conj {s s' : NativeSporadic.B} (hs : orderOf s = 27) (hs' : orderOf s' = 27) :
    IsConj s s' := by
  open CFSG.LeanEval.Ore.BD.B3B in
  obtain ⟨hD, hS⟩ := CFSG.LeanEval.Ore.B3B.Setup.mk' D0 hC_D0 CFSG.LeanEval.Ore.B3B.S_card_ge
  have SF := CFSG.LeanEval.Ore.B3B.sfacts hS
  obtain ⟨S9⟩ := S9_D0
  have key : ∀ r : NativeSporadic.B, orderOf r = 27 →
      IsConj r (CFSG.LeanEval.Ore.B3B.lift9 S9 CFSG.LeanEval.Ore.B3B.u0) := by
    intro r hr
    obtain ⟨c, hc, h9⟩ := order27_normalize hr
    exact (isConj_iff.2 ⟨c, rfl⟩ : IsConj r (c * r * c⁻¹)).trans (hD.conj_to_lift9 S9 SF hc h9)
  exact (key s hs).trans (key s' hs').symm

theorem orderOf_πB_of_order27 {y : ↥(cent tGmat)} (hy : orderOf y = 27) :
    orderOf (πB y) = 27 := by
  have h : (πB y) ^ 27 = 1 := by rw [← map_pow, ← hy, pow_orderOf_eq_one, map_one]
  have hdvd : orderOf (πB y) ∣ 3 ^ 3 := by
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]; exact orderOf_dvd_of_pow_eq_one h
  obtain ⟨k, hk, hke⟩ := (Nat.dvd_prime_pow (by norm_num)).1 hdvd
  have hk3 : k = 3 := by
    by_contra hne
    have h9 : (πB y) ^ 9 = 1 := by
      have : orderOf (πB y) ∣ 9 := by
        rw [hke, show (9 : ℕ) = 3 ^ 2 by norm_num]
        exact pow_dvd_pow 3 (by omega)
      exact orderOf_dvd_iff_pow_eq_one.1 this
    have hker : y ^ 9 ∈ πB.ker := by rw [MonoidHom.mem_ker, map_pow]; exact h9
    rw [πB_ker] at hker
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hker
    have hsq : (y ^ 9) ^ 2 = 1 := by
      rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      change (tC ^ 2) ^ n = 1
      rw [tC_sq, one_zpow]
    have h27y : y ^ 27 = 1 := hy ▸ pow_orderOf_eq_one y
    have h3 : (y ^ 9) ^ 3 = 1 := by rw [← pow_mul]; exact h27y
    have : y ^ 9 = 1 := by
      have d2 := orderOf_dvd_of_pow_eq_one hsq
      have d3 := orderOf_dvd_of_pow_eq_one h3
      have : orderOf (y ^ 9) = 1 := Nat.eq_one_of_dvd_one (by
        have := Nat.dvd_gcd d2 d3
        simpa using this)
      exact orderOf_eq_one_iff.1 this
    have := orderOf_dvd_of_pow_eq_one this
    rw [hy] at this
    omega
  rw [hke, hk3]; norm_num

theorem cgen_order27_conj' {y y' : ↥(cent tGmat)} (hy : orderOf y = 27) (hy' : orderOf y' = 27) :
    ∃ c : ↥(cent tGmat), c * y * c⁻¹ = y' := by
  obtain ⟨cb, hcb⟩ := isConj_iff.1
    (B_order27_conj (orderOf_πB_of_order27 hy) (orderOf_πB_of_order27 hy'))
  obtain ⟨c, rfl⟩ := πB_surj cb
  refine ⟨c, ?_⟩
  have hu : orderOf (c * y * c⁻¹) = 27 := by
    have : c * y * c⁻¹ = (MulAut.conj c) y := by simp [MulAut.conj_apply]
    rw [this, MulEquiv.orderOf_eq, hy]
  have hker : c * y * c⁻¹ * y'⁻¹ ∈ πB.ker := by
    rw [MonoidHom.mem_ker]; simp only [map_mul, map_inv]; rw [hcb]; simp
  rw [πB_ker] at hker
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hker
  have hn' : c * y * c⁻¹ = tC ^ n * y' := by
    have : tC ^ n = c * y * c⁻¹ * y'⁻¹ := hn
    rw [this]; group
  have hcomm : Commute (tC ^ n) y' :=
    (Commute.zpow_right (show Commute y' tC from tC_central y') n).symm
  have h27 : (c * y * c⁻¹) ^ 27 = 1 := by rw [← hu]; exact pow_orderOf_eq_one _
  have h27' : y' ^ 27 = 1 := hy' ▸ pow_orderOf_eq_one y'
  rw [hn', hcomm.mul_pow, h27', mul_one, ← zpow_natCast, ← zpow_mul] at h27
  have e : tC ^ (n * (27 : ℕ)) = tC ^ n := by
    have : n * ((27 : ℕ) : ℤ) = n + 2 * (13 * n) := by push_cast; ring
    have h2 : tC ^ (2 : ℤ) = 1 := by rw [zpow_ofNat]; exact tC_sq
    rw [this, zpow_add, zpow_mul, h2, one_zpow, mul_one]
  rw [e] at h27
  rw [hn', h27, one_mul]

end CFSG.LeanEval.Ore.BM
