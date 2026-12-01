module

public import LeanEval.Ore.Sporadic.Local.BA.Final
public import Mathlib.GroupTheory.Sylow

/-!
# B-A3/A7 input: a Sylow 2-subgroup of `B` inside `KB`, as the preimage of a Sylow 2-subgroup of `Co2`

`P := θ⁻¹(S)` for a Sylow 2-subgroup `S` of `Co2` has order `|E|·|S| = 2^23·2^18 = 2^41 = |B|₂`, hence is
a Sylow 2-subgroup of `B`; it contains `E` and lies in `KB`.  So every 2-element of `B` is conjugate into
`KB` with a 2-element image under `θ`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Monster.B CFSG.Monster.B.CTIB MulOpposite CFSG.Blueprint CFSG.Blueprint.NativeSporadic
  CFSG.Sporadic.Co2Cert

theorem card_E : Nat.card E = 2 ^ 23 := by
  have h1 : E.map ηB = Ebar.op := Subgroup.map_comap_eq_self_of_surjective ηB_surjective _
  rw [← Subgroup.card_map_of_injective ηB_injective, h1, Short.natCard_op_eq]
  exact Ebar_extraspecial.2

theorem card_KB_eq : Nat.card KB = 2 ^ 23 * Nat.card NativeSporadic.Co2 := by
  rw [card_KB, natCard_Co2]; norm_num

theorem natCard_B : Nat.card NativeSporadic.B = 2 ^ 41 * 1889375872099856765625 := by
  have := card_carrierB
  exact this

theorem factorization_B : (Nat.card NativeSporadic.B).factorization 2 = 41 := by
  rw [natCard_B, Nat.factorization_mul (by positivity) (by norm_num)]
  have h : (1889375872099856765625 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.Prime.factorization_self Nat.prime_two, h]
  rfl

theorem factorization_Co2 : (Nat.card NativeSporadic.Co2).factorization 2 = 18 := by
  rw [natCard_Co2, show (42305421312000 : ℕ) = 2 ^ 18 * 161382375 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num)]
  have h : (161382375 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.Prime.factorization_self Nat.prime_two, h]
  rfl

instance : Finite NativeSporadic.B := Nat.finite_of_card_ne_zero (by rw [natCard_B]; norm_num)

instance : Finite NativeSporadic.Co2 := Nat.finite_of_card_ne_zero (by rw [natCard_Co2]; norm_num)

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- a Sylow 2-subgroup of `Co2` -/
@[expose] noncomputable def S2 : Sylow 2 NativeSporadic.Co2 := Classical.choice inferInstance

theorem card_S2 : Nat.card (S2 : Subgroup NativeSporadic.Co2) = 2 ^ 18 := by
  rw [Sylow.card_eq_multiplicity, factorization_Co2]

/-- `θ⁻¹(S)` inside `KB` -/
@[expose] noncomputable def Kp : Subgroup KB := (S2 : Subgroup NativeSporadic.Co2).comap theta

/-- the Sylow 2-subgroup of `B` -/
@[expose] noncomputable def Pb : Subgroup NativeSporadic.B := Kp.map KB.subtype

theorem card_Kp : Nat.card Kp = 2 ^ 41 := by
  have hI : Kp.index = (S2 : Subgroup NativeSporadic.Co2).index :=
    Subgroup.index_comap_of_surjective _ theta_surjective
  have h1 := Subgroup.card_mul_index Kp
  have h2 := Subgroup.card_mul_index (S2 : Subgroup NativeSporadic.Co2)
  rw [card_S2] at h2
  have hne : (S2 : Subgroup NativeSporadic.Co2).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  rw [card_KB_eq, ← h2, hI] at h1
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne)
  rw [h1]
  ring

theorem card_Pb : Nat.card Pb = 2 ^ 41 := by
  rw [Pb, Subgroup.card_map_of_injective (Subgroup.subtype_injective _), card_Kp]

/-- `Pb` is a Sylow 2-subgroup of `B` -/
@[expose] noncomputable def sylowP : Sylow 2 NativeSporadic.B :=
  Sylow.ofCard Pb (by rw [card_Pb, factorization_B])

theorem sylowP_coe : (sylowP : Subgroup NativeSporadic.B) = Pb := rfl

theorem Pb_le_KB : Pb ≤ KB := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem E_le_Pb : E ≤ Pb := by
  intro x hx
  refine ⟨⟨x, E_le_H hx⟩, ?_, rfl⟩
  show theta ⟨x, E_le_H hx⟩ ∈ (S2 : Subgroup NativeSporadic.Co2)
  rw [(theta_eq_one _).2 hx]
  exact Subgroup.one_mem _

/-- every 2-element of `B` is conjugate into `Pb ≤ KB` -/
theorem two_element_conj (g : NativeSporadic.B) (k : ℕ) (hg : g ^ (2 ^ k) = 1) :
    ∃ x : NativeSporadic.B, x * g * x⁻¹ ∈ Pb := by
  have hp : IsPGroup 2 (Subgroup.zpowers g) := by
    rintro ⟨y, hy⟩
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    refine ⟨k, Subtype.ext ?_⟩
    show (g ^ i) ^ (2 ^ k) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg, one_zpow]
  obtain ⟨Q, hQ⟩ := IsPGroup.exists_le_sylow hp
  obtain ⟨y, hy⟩ := MulAction.IsPretransitive.exists_smul_eq (M := NativeSporadic.B) sylowP Q
  refine ⟨y⁻¹, ?_⟩
  have hgQ : g ∈ (Q : Subgroup NativeSporadic.B) := hQ (Subgroup.mem_zpowers g)
  rw [← hy] at hgQ
  have := (Subgroup.mem_pointwise_smul_iff_inv_smul_mem).1 hgQ
  rw [sylowP_coe, MulAut.smul_def, ← map_inv, MulAut.conj_apply] at this
  exact this

/-- every 2-element of `B` is conjugate into `KB`, with a 2-element image in `Co2` -/
theorem two_element_to_Co2 (g : NativeSporadic.B) (k : ℕ) (hg : g ^ (2 ^ k) = 1) :
    ∃ x : NativeSporadic.B, ∃ h : x * g * x⁻¹ ∈ KB, theta ⟨x * g * x⁻¹, h⟩ ^ (2 ^ k) = 1 := by
  obtain ⟨x, hx⟩ := two_element_conj g k hg
  refine ⟨x, Pb_le_KB hx, ?_⟩
  rw [← map_pow]
  have : (⟨x * g * x⁻¹, Pb_le_KB hx⟩ : KB) ^ (2 ^ k) = 1 := by
    apply Subtype.ext
    show (x * g * x⁻¹) ^ (2 ^ k) = 1
    rw [conj_pow, hg]; simp
  rw [this, map_one]

end CFSG.LeanEval.Ore.Sporadic.Local.BA
