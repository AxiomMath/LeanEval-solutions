module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.DStar.Families.E6Witness
public import CFSG.LieType.Steinberg.CentralExt.TwistedE6Center

/-!
# `δ*`: `²E₆`, the centre is a single commutator (node `qs-dstar-asm`)

For `q ≡ 2 (mod 3)`, `ζ ∈ F_{q²}` of order `3` and `θ = (·)^q`: the elements `A = n₁ n₃ n₆ n₅`
and `B = h₃(ζ²) h₅(ζ)` of the simply connected `E₆(q²)` are fixed by the twisted Frobenius `σ`,
and `[A, B] = tvec ζ e6c` generates the centre of the fixed group.
-/

public section

namespace NikolovSegal.Quasisimple.DStarFam

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.CentralExt.MinusculeClosed CFSG.LieType.Steinberg.CentralExt.AdjointClosed
  CFSG.LieType.Steinberg.CentralExt.TwistedE6Closed
open scoped commutatorElement

/-- Exponent vector of the torus element `B`. -/
def twe6m : Fin (Tag.rank .E6) → ℤ := fun l => if (l : ℕ) = 2 then 2 else if (l : ℕ) =
                                                 4 then 1 else 0

theorem twe6_weyl_vector (l : Fin (Tag.rank .E6)) :
    (3 : ℤ) ∣ tPhi _ (e6n 0) (tPhi _ (e6n 2) (tPhi _ (e6n 5) (tPhi _ (e6n 4) twe6m))) l -
      twe6m l - e6c l := by
  fin_cases l <;>
    simp [tPhi, e6_cartan_table, Fin.sum_univ_succ, twe6m, e6c, e6n] <;> decide

theorem rhoPerm_vals :
    rhoPerm (e6n 0) = e6n 5 ∧ rhoPerm (e6n 5) = e6n 0 ∧ rhoPerm (e6n 2) = e6n 4 ∧
      rhoPerm (e6n 4) = e6n 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem twe6_witness {K : Type} [Field K] [Finite K] (θ : K →+* K) (q : ℕ)
    (hθq : ∀ c, θ c = c ^ q) (hq : q % 3 = 2) (hK : Nat.card K = q ^ 2) (ζ : Kˣ)
    (hζ : orderOf ζ = 3) :
    ∃ A B : fixedGroup K θ, ⁅A, B⁆ ∈ Subgroup.center (fixedGroup K θ) ∧
      Subgroup.center (fixedGroup K θ) ≤ Subgroup.zpowers ⁅A, B⁆ := by
  classical
  have hζ3 : ζ ^ 3 = 1 := hζ ▸ pow_orderOf_eq_one ζ
  have hV := e6Data_valid
  have hθθ : ∀ c, θ (θ c) = c := theta_theta_of_card hK hθq
  let n0 := hV.nm K (e6n 0)
  let n2 := hV.nm K (e6n 2)
  let n4 := hV.nm K (e6n 4)
  let n5 := hV.nm K (e6n 5)
  let u : Fin (Tag.rank .E6) → Kˣ := fun l => ζ ^ twe6m l
  let w : (Fin (Tag.rank .E6) → Kˣ) :=
    tAct _ K (e6n 0) (tAct _ K (e6n 2) (tAct _ K (e6n 5) (tAct _ K (e6n 4) u)))
  have hw : w = fun l => ζ ^ tPhi _ (e6n 0) (tPhi _ (e6n 2) (tPhi _ (e6n 5)
      (tPhi _ (e6n 4) twe6m))) l := by
    simp only [w, u, tAct_zpow]
  let A : e6Data_valid.minGroup K := n0 * n2 * n5 * n4
  have hconj : (n0 * n2 * n5 * n4) * minTorus hV K u * (n0 * n2 * n5 * n4)⁻¹ =
      minTorus hV K w := by
    have e4 := nm_conj_minTorus hV K (e6n 4) u
    have e5 := nm_conj_minTorus hV K (e6n 5) (tAct _ K (e6n 4) u)
    have e2 := nm_conj_minTorus hV K (e6n 2) (tAct _ K (e6n 5) (tAct _ K (e6n 4) u))
    have e0 := nm_conj_minTorus hV K (e6n 0)
      (tAct _ K (e6n 2) (tAct _ K (e6n 5) (tAct _ K (e6n 4) u)))
    simp only [n0, n2, n4, n5] at *
    generalize hV.nm K (e6n 0) = m0 at *
    generalize hV.nm K (e6n 2) = m2 at *
    generalize hV.nm K (e6n 4) = m4 at *
    generalize hV.nm K (e6n 5) = m5 at *
    calc m0 * m2 * m5 * m4 * minTorus hV K u * (m0 * m2 * m5 * m4)⁻¹
        = m0 * (m2 * (m5 * (m4 * minTorus hV K u * m4⁻¹) * m5⁻¹) * m2⁻¹) * m0⁻¹ := by group
      _ = _ := by rw [e4, e5, e2, e0]
  have hcomm : ⁅A, minTorus hV K u⁆ = minTorus hV K (w * u⁻¹) := by
    rw [commutatorElement_def]
    simp only [A]
    rw [hconj, map_mul, map_inv]
  have hwu : w * u⁻¹ = tvec ζ e6c := by
    funext l
    rw [hw]
    simp only [Pi.mul_apply, Pi.inv_apply, u, tvec]
    rw [← zpow_neg, ← zpow_add]
    have := twe6_weyl_vector l
    have h3 : ζ ^ (tPhi _ (e6n 0) (tPhi _ (e6n 2) (tPhi _ (e6n 5) (tPhi _ (e6n 4) twe6m))) l
        + -twe6m l - e6c l) = 1 :=
      zpow_eq_one_of_three_dvd hζ3 (by convert this using 1; ring)
    rw [zpow_sub] at h3
    exact mul_inv_eq_one.1 h3
  obtain ⟨r05, r50, r24, r42⟩ := rhoPerm_vals
  have c50 : Commute n5 n0 :=
    Commute.symm (hV.nm_comm K (i := e6n 0) (j := e6n 5) (by decide) (by decide))
  have c52 : Commute n5 n2 :=
    Commute.symm (hV.nm_comm K (i := e6n 2) (j := e6n 5) (by decide) (by decide))
  have c40 : Commute n4 n0 :=
    Commute.symm (hV.nm_comm K (i := e6n 0) (j := e6n 4) (by decide) (by decide))
  have c42 : Commute n4 n2 :=
    Commute.symm (hV.nm_comm K (i := e6n 2) (j := e6n 4) (by decide) (by decide))
  have hAfix : sigma K θ A = A := by
    simp only [A, map_mul, n0, n2, n4, n5, sigma_nm, r05, r50, r24, r42]
    have hblk : Commute (n5 * n4) (n0 * n2) :=
      (c50.mul_left c40).mul_right (c52.mul_left c42)
    calc _ = (n5 * n4) * (n0 * n2) := by simp only [n0, n2, n4, n5]; group
      _ = (n0 * n2) * (n5 * n4) := hblk.eq
      _ = _ := by simp only [n0, n2, n4, n5]; group
  have hu : u = Pi.mulSingle (e6n 2) (ζ ^ 2) * Pi.mulSingle (e6n 4) ζ := by
    funext l
    fin_cases l <;> simp [u, twe6m, Pi.mulSingle_apply, e6n, Fin.ext_iff]
  have hBfix : sigma K θ (minTorus hV K u) = minTorus hV K u := by
    obtain ⟨t, ht⟩ : ∃ t : ℕ, q = 3 * t + 2 := ⟨q / 3, by omega⟩
    have h1 : Units.map (θ : K →* K) ζ = ζ ^ 2 := by
      apply Units.ext
      simp only [Units.coe_map, MonoidHom.coe_coe, hθq, Units.val_pow_eq_pow_val]
      rw [ht, pow_add, pow_mul]
      have : (ζ : K) ^ 3 = 1 := by
        have := congrArg Units.val hζ3
        simpa using this
      rw [this, one_pow, one_mul]
    have h2 : Units.map (θ : K →* K) (ζ ^ 2) = ζ := by
      rw [map_pow, h1, ← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, hζ3, one_mul, pow_one]
    rw [hu, map_mul, minTorus_mulSingle, minTorus_mulSingle, map_mul, sigma_hm, sigma_hm, r24, r42,
      h1, h2, ← minTorus_mulSingle, ← minTorus_mulSingle, ← map_mul, ← map_mul, mul_comm]
  let A' : fixedGroup K θ := ⟨A, hAfix⟩
  let B' : fixedGroup K θ := ⟨minTorus hV K u, hBfix⟩
  have hcoe : ((⁅A', B'⁆ : fixedGroup K θ) : e6Data_valid.minGroup K) =
      minTorus hV K (tvec ζ e6c) := by
    rw [← hwu, ← hcomm]
    rfl
  have hcenG : minTorus hV K (tvec ζ e6c) ∈ Subgroup.center (e6Data_valid.minGroup K) :=
    (minTorus_mem_center_iff hV K _).2 (tvec_mem_centerChars (n := 3) hζ3 e6c_dvd)
  have hcen : ⁅A', B'⁆ ∈ Subgroup.center (fixedGroup K θ) :=
    mem_center_of_coe_mem_center θ (by rw [hcoe]; exact hcenG)
  refine ⟨A', B', hcen, ?_⟩
  have hne : ⁅A', B'⁆ ≠ 1 := by
    intro h1
    have h2 : minTorus hV K (tvec ζ e6c) = 1 := by rw [← hcoe, h1]; rfl
    rw [← map_one (minTorus hV K)] at h2
    have h3 := congrFun (minTorus_injective hV K h2) (e6n 0)
    simp only [tvec, Pi.one_apply] at h3
    rw [show e6c (e6n 0) = 1 from rfl, zpow_one] at h3
    have : orderOf ζ = 1 := orderOf_eq_one_iff.2 h3
    omega
  obtain ⟨hcard, -⟩ := card_center_fixedGroup hK hθq
  have h3 : 3 ∣ q + 1 := by omega
  rw [Nat.gcd_eq_left h3] at hcard
  haveI : Finite (Subgroup.center (fixedGroup K θ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hle : Subgroup.zpowers ⁅A', B'⁆ ≤ Subgroup.center (fixedGroup K θ) :=
    Subgroup.zpowers_le.2 hcen
  have hdvd : orderOf ⁅A', B'⁆ ∣ 3 := by
    rw [← hcard, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hle
  have hord : orderOf ⁅A', B'⁆ = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) hne
    · exact h
  exact (Subgroup.eq_of_le_of_card_ge hle (by
    rw [hcard, Nat.card_zpowers, hord])).ge

end NikolovSegal.Quasisimple.DStarFam
