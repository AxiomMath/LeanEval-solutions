module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.MinTorus
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.DStar.Families.MinBlock
public import CFSG.LieType.Steinberg.CentralExt.MinusculeCenter
public import CFSG.LieType.Steinberg.CentralExt.MinusculeCenter

/-!
# `δ*`: `E₆`, the centre is a single commutator (node `qs-dstar-asm`)

Let `ζ` be a primitive cube root of unity.  In simply connected `E₆(K)`, with
`A = n₁ n₃ n₅ n₆` (Weyl lifts, Bourbaki labels) and `B = h₃(ζ²) h₆(ζ²)`, one has
`[A, B] = tvec ζ e6c`, a generator of the centre.
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley
  CFSG.LieType.Steinberg.CentralExt.MinusculeClosed CFSG.LieType.Steinberg.CentralExt.AdjointClosed
open scoped commutatorElement

abbrev e6n (k : ℕ) (h : k < 6 := by decide) : Fin (Tag.rank .E6) := ⟨k, h⟩

theorem e6_cartan_table : ∀ l j : Fin (Tag.rank .E6), Tag.cartan .E6 l j =
    (![![2, 0, -1, 0, 0, 0], ![0, 2, 0, -1, 0, 0], ![-1, 0, 2, -1, 0, 0], ![0, -1, -1, 2, -1, 0],
      ![0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, -1, 2]] : Matrix (Fin 6) (Fin 6) ℤ) l j := by
  intro l j
  fin_cases l <;> fin_cases j <;> rfl

theorem zpow_eq_one_of_three_dvd {K : Type} [Field K] {ζ : Kˣ} (hζ : ζ ^ 3 = 1) {n : ℤ}
    (h : (3 : ℤ) ∣ n) : ζ ^ n = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [zpow_mul]
  simp [hζ]

/-- Exponent vector of the starting torus element. -/
def e6m : Fin (Tag.rank .E6) → ℤ := ![0, 0, 2, 0, 0, 2]

theorem e6_weyl_vector (l : Fin (Tag.rank .E6)) :
    (3 : ℤ) ∣ tPhi _ (e6n 0) (tPhi _ (e6n 2) (tPhi _ (e6n 4) (tPhi _ (e6n 5) e6m))) l -
      e6m l - e6c l := by
  fin_cases l <;>
    simp [tPhi, e6_cartan_table, Fin.sum_univ_succ, e6m, e6c, e6n] <;> decide

theorem e6_witness (K : Type) [Field K] [Finite K] (ζ : Kˣ) (hζ : orderOf ζ = 3) :
    ∃ A B : e6Data_valid.minGroup K,
      ⁅A, B⁆ ∈ Subgroup.center (e6Data_valid.minGroup K) ∧
        Subgroup.center (e6Data_valid.minGroup K) ≤ Subgroup.zpowers ⁅A, B⁆ := by
  classical
  have hζ3 : ζ ^ 3 = 1 := hζ ▸ pow_orderOf_eq_one ζ
  have hV := e6Data_valid
  let u : Fin (Tag.rank .E6) → Kˣ := fun l => ζ ^ e6m l
  let A : e6Data_valid.minGroup K := hV.nm K (e6n 0) * hV.nm K (e6n 2) * hV.nm K (e6n 4) * hV.nm K (e6n 5)
  let w : (Fin (Tag.rank .E6) → Kˣ) := tAct _ K (e6n 0) (tAct _ K (e6n 2) (tAct _ K (e6n 4) (tAct _ K (e6n 5) u)))
  have hw : w = fun l => ζ ^ tPhi _ (e6n 0) (tPhi _ (e6n 2) (tPhi _ (e6n 4) (tPhi _ (e6n 5) e6m))) l := by
    simp only [w, u, tAct_zpow]
  have hconj : (hV.nm K (e6n 0) * hV.nm K (e6n 2) * hV.nm K (e6n 4) * hV.nm K (e6n 5)) * minTorus hV K u *
      (hV.nm K (e6n 0) * hV.nm K (e6n 2) * hV.nm K (e6n 4) * hV.nm K (e6n 5))⁻¹ = minTorus hV K w := by
    have e5 := nm_conj_minTorus hV K (e6n 5) u
    have e4 := nm_conj_minTorus hV K (e6n 4) (tAct _ K (e6n 5) u)
    have e2 := nm_conj_minTorus hV K (e6n 2) (tAct _ K (e6n 4) (tAct _ K (e6n 5) u))
    have e0 := nm_conj_minTorus hV K (e6n 0)
      (tAct _ K (e6n 2) (tAct _ K (e6n 4) (tAct _ K (e6n 5) u)))
    generalize hV.nm K (e6n 0) = n0 at *
    generalize hV.nm K (e6n 2) = n2 at *
    generalize hV.nm K (e6n 4) = n4 at *
    generalize hV.nm K (e6n 5) = n5 at *
    calc n0 * n2 * n4 * n5 * minTorus hV K u * (n0 * n2 * n4 * n5)⁻¹
        = n0 * (n2 * (n4 * (n5 * minTorus hV K u * n5⁻¹) * n4⁻¹) * n2⁻¹) * n0⁻¹ := by group
      _ = _ := by rw [e5, e4, e2, e0]
  have hcomm : ⁅A, minTorus hV K u⁆ = minTorus hV K (w * u⁻¹) := by
    rw [commutatorElement_def]
    simp only [A]
    rw [hconj, map_mul, map_inv]
  have hwu : w * u⁻¹ = tvec ζ e6c := by
    funext l
    rw [hw]
    simp only [Pi.mul_apply, Pi.inv_apply, u, tvec]
    rw [← zpow_neg, ← zpow_add]
    have := e6_weyl_vector l
    have h3 : ζ ^ (tPhi _ (e6n 0) (tPhi _ (e6n 2) (tPhi _ (e6n 4) (tPhi _ (e6n 5) e6m))) l + -e6m l
        - e6c l) = 1 := zpow_eq_one_of_three_dvd hζ3 (by convert this using 1; ring)
    rw [zpow_sub] at h3
    exact mul_inv_eq_one.1 h3
  have hcen : ⁅A, minTorus hV K u⁆ ∈ Subgroup.center (e6Data_valid.minGroup K) := by
    rw [hcomm, hwu, minTorus_mem_center_iff]
    exact tvec_mem_centerChars (n := 3) hζ3 e6c_dvd
  refine ⟨A, minTorus hV K u, hcen, ?_⟩
  have hne : ⁅A, minTorus hV K u⁆ ≠ 1 := by
    intro h1
    rw [hcomm, hwu, ← map_one (minTorus hV K)] at h1
    have h2 := congrFun (minTorus_injective hV K h1) (e6n 0)
    simp only [tvec, Pi.one_apply] at h2
    rw [show e6c (e6n 0) = 1 from rfl, zpow_one] at h2
    have : orderOf ζ = 1 := orderOf_eq_one_iff.2 h2
    omega
  obtain ⟨hcard, -⟩ := card_center_e6 K
  have h3 : 3 ∣ Nat.card K - 1 := by
    haveI : Fintype K := Fintype.ofFinite K
    have : orderOf ζ ∣ Fintype.card Kˣ := orderOf_dvd_card
    rw [hζ, Fintype.card_units, ← Nat.card_eq_fintype_card] at this
    exact this
  have h2 : Nat.gcd 3 (Nat.card K - 1) = 3 := Nat.gcd_eq_left h3
  rw [h2] at hcard
  haveI : Finite (Subgroup.center (e6Data_valid.minGroup K)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hle : Subgroup.zpowers ⁅A, minTorus hV K u⁆ ≤ Subgroup.center (e6Data_valid.minGroup K) :=
    Subgroup.zpowers_le.2 hcen
  have hdvd : orderOf ⁅A, minTorus hV K u⁆ ∣ 3 := by
    rw [← hcard, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hle
  have hord : orderOf ⁅A, minTorus hV K u⁆ = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hne
    · exact h
  exact (Subgroup.eq_of_le_of_card_ge hle (by
    rw [hcard, Nat.card_zpowers, hord])).ge

end NikolovSegal.Quasisimple.DStarFam
