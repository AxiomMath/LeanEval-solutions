module

public import LeanEval.Ore.Sporadic.M3B.P16.WordEval
public import LeanEval.Ore.Sporadic.M3B.P16.Lift

/-!
# P16 (4): `hrat` — `aH0` is rational in `H0`

`ρ aH0 = aMat` is conjugate to `aMat^2` in `ρ(H0)` by `wordU hWord` (GAP word, 1ecb2b24); an exact
lift through `ker ρ` (a `5'`-group) gives `h ∈ H0` with `h aH0 h⁻¹ = aH0^k` for every `5 ∤ k`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.B.Pinned CFSG.Monster.Generated
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- `aH0` as an element of `H0` -/
@[expose] noncomputable def AH0 (hB : Bridge) : H0 := ⟨aH0, aH0_mem hB⟩

/-- `ρ aH0` -/
@[expose] noncomputable def aR (hB : Bridge) : GL (Fin 12) (ZMod 3) := rhoH0 (AH0 hB)

theorem coe_aR (hB : Bridge) : (aR hB : Matrix (Fin 12) (Fin 12) (ZMod 3)) = aMat := by
  have h := rhoH0_apply (AH0 hB) (aH0_mem hB).1
  rw [aR, h, coe_rhoL]
  exact actMat_aH0 hB

theorem aR_mem (hB : Bridge) : aR hB ∈ rhoH0.range := ⟨AH0 hB, rfl⟩

theorem uR_conj (hB : Bridge) : wordU hWord * aR hB * (wordU hWord)⁻¹ = aR hB ^ 2 := by
  have : wordU hWord * aR hB = aR hB ^ 2 * wordU hWord := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, coe_aR, coe_wordU]
    exact hWord_conj
  rw [this]; group

theorem aR_pow_five (hB : Bridge) : aR hB ^ 5 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_aR, Units.val_one]
  exact aMat_pow5

section lift

variable (hB : Bridge)

theorem orderOf_AH0 : orderOf (AH0 hB) = 5 := by
  have := orderOf_aH0 hB
  rw [← this]
  exact (Subgroup.orderOf_mk _ _)

/-- from an `R`-conjugacy `r aR r⁻¹ = aR^m` (`5 ∤ m`), an `H0`-conjugacy -/
theorem conj_of_R (hN : ¬ 5 ∣ Nat.card rhoH0.ker) {r : GL (Fin 12) (ZMod 3)} (hr : r ∈ rhoH0.range) {m : ℕ}
    (hm : ¬ 5 ∣ m) (hrc : r * aR hB * r⁻¹ = aR hB ^ m) :
    ∃ h ∈ H0, h * aH0 * h⁻¹ = aH0 ^ m := by
  haveI : Finite H0 := inferInstance
  obtain ⟨g0, hg0⟩ := hr
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 5)
  have hy : orderOf (AH0 hB ^ m) = 5 := by
    rw [orderOf_pow' _ hm0, orderOf_AH0 hB,
      (Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm))]
  have hz : orderOf (g0 * AH0 hB * g0⁻¹) = 5 := by
    have := MulEquiv.orderOf_eq (MulAut.conj g0) (AH0 hB)
    rw [MulAut.conj_apply] at this
    rw [this, orderOf_AH0 hB]
  obtain ⟨h, hh⟩ := lift_conj_exact rhoH0 (p := 5) (by norm_num) hN hy hz (by
    rw [map_mul, map_mul, map_inv, map_pow, hg0]
    exact hrc)
  refine ⟨((h * g0 : H0) : Gmat), (h * g0).2, ?_⟩
  have := congrArg Subtype.val hh
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] at this
  have e : ((h * g0 : H0) : Gmat) * aH0 * ((h * g0 : H0) : Gmat)⁻¹ =
      (h : Gmat) * ((g0 : Gmat) * aH0 * (g0 : Gmat)⁻¹) * (h : Gmat)⁻¹ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev]; group
  rw [e]
  exact this

theorem aR_conjs (hB : Bridge) :
    wordU hWord ^ 2 * aR hB * (wordU hWord ^ 2)⁻¹ = aR hB ^ 4 ∧
    wordU hWord ^ 3 * aR hB * (wordU hWord ^ 3)⁻¹ = aR hB ^ 3 := by
  set u := wordU hWord
  set a := aR hB
  have h1 : u * a * u⁻¹ = a ^ 2 := uR_conj hB
  have h5 : a ^ 5 = 1 := aR_pow_five hB
  have h2 : u ^ 2 * a * (u ^ 2)⁻¹ = a ^ 4 := by
    calc u ^ 2 * a * (u ^ 2)⁻¹ = u * (u * a * u⁻¹) * u⁻¹ := by rw [pow_two]; group
      _ = u * a ^ 2 * u⁻¹ := by rw [h1]
      _ = (u * a * u⁻¹) ^ 2 := by rw [pow_two, pow_two]; group
      _ = a ^ 4 := by rw [h1, ← pow_mul]
  refine ⟨h2, ?_⟩
  calc u ^ 3 * a * (u ^ 3)⁻¹ = u * (u ^ 2 * a * (u ^ 2)⁻¹) * u⁻¹ := by rw [pow_succ', pow_two]; group
    _ = u * a ^ 4 * u⁻¹ := by rw [h2]
    _ = (u * a * u⁻¹) ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; group
    _ = a ^ 3 := by
        rw [h1, ← pow_mul]
        calc a ^ (2 * 4) = a ^ 5 * a ^ 3 := by rw [← pow_add]
          _ = a ^ 3 := by rw [h5, one_mul]

/-- **hrat** for `H0`: `aH0` is rational in `H0` (given that `ker ρ` has order prime to 5) -/
theorem hrat_H0 (hB : Bridge) (hN : ¬ 5 ∣ Nat.card rhoH0.ker) :
    ∀ k : ℤ, ¬ (5 : ℤ) ∣ k → ∃ h ∈ H0, h * aH0 * h⁻¹ = aH0 ^ k := by
  intro k hk
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hu : wordU hWord ∈ rhoH0.range := wordU_mem hWord
  obtain ⟨c1, c2⟩ := aR_conjs hB
  have hr : (k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) := by omega
  have hpow : aH0 ^ k = aH0 ^ (k % 5) := by
    rw [← zpow_mod_orderOf, orderOf_aH0 hB]; norm_cast
  rcases hr with h | h | h | h
  · refine ⟨1, H0.one_mem, ?_⟩
    rw [hpow, h]; simp
  · obtain ⟨g, hg, e⟩ := conj_of_R hB hN (r := wordU hWord) hu (m := 2) (by norm_num)
      (by rw [uR_conj hB])
    exact ⟨g, hg, by rw [hpow, h]; simpa using e⟩
  · obtain ⟨g, hg, e⟩ := conj_of_R hB hN (r := wordU hWord ^ 3) (Subgroup.pow_mem _ hu 3)
      (m := 3) (by norm_num) (by rw [c2])
    exact ⟨g, hg, by rw [hpow, h]; simpa using e⟩
  · obtain ⟨g, hg, e⟩ := conj_of_R hB hN (r := wordU hWord ^ 2) (Subgroup.pow_mem _ hu 2)
      (m := 4) (by norm_num) (by rw [c1])
    exact ⟨g, hg, by rw [hpow, h]; simpa using e⟩

end lift

end CFSG.LeanEval.Ore.M3B
