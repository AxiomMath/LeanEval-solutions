module

public import LeanEval.Ore.Sporadic.Local.CyclicFixCount
public import LeanEval.Ore.Sporadic.PrimeGraph
public import LeanEval.Ore.Sporadic.Local.Sylow
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-!
# No element of order `77`: the fixed-space argument over `F₅`

Let `u` (order 7) commute with `w` (order 11) in `GL_n(F₅)`, and let `W = ker Φa(w)` for a factor
`Φa` of `Φ₁₁` with `Φa(1) ≠ 0`. `W` is `u`- and `w`-invariant and `w` has no nonzero fixed vector on
`W`. For `R = W (u - 1)`:
* `⟨w⟩` acts freely on `R ∖ 0`, so `11 ∣ 5^r - 1`, i.e. `5 ∣ r`;
* `u` has no nonzero fixed vector on `R` (`7 v = Σ uⁱ (u - 1) y = (u⁷ - 1) y = 0`), so `6 ∣ r`;
* `r = dim W - dim (W ∩ Fix u) ≥ dim W - dim Fix u`.
With `dim W = 50` and `dim Fix u = 15`, `r ∈ [35, 50]` and `30 ∣ r`: impossible.
-/

public section

namespace CFSG.LeanEval.Ore.Ly77

open Matrix CFSG.LeanEval.Ore.Cyclic.FixCount

variable {n : ℕ}

local instance fact5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 5)

/-- `Φa(M) = M⁵ + 2 M⁴ - M³ + M² + M - 1` (over `F₅`). -/
@[expose] def phiA (M : Mat) : Mat :=
  M ^ 5 + (2 : ZMod 5) • M ^ 4 + (4 : ZMod 5) • M ^ 3 + M ^ 2 + M + (4 : ZMod 5) • (1 : Mat)

theorem phiA_comm {M X : Mat} (h : M * X = X * M) : phiA M * X = X * phiA M := by
  have hc : Commute M X := h
  have := ((((((hc.pow_left 5).add_left ((hc.pow_left 4).smul_left (2 : ZMod 5))).add_left
    ((hc.pow_left 3).smul_left (4 : ZMod 5))).add_left (hc.pow_left 2)).add_left hc).add_left
    ((Commute.one_left X).smul_left (4 : ZMod 5)))
  exact this.eq

theorem phiA_fix {M : Mat} {v : Fin n → ZMod 5} (h : v ᵥ* M = v) : v ᵥ* phiA M = (3 : ZMod 5) • v := by
  have hp := vecMul_pow_of_fix h
  simp only [phiA, vecMul_add, vecMul_smul, hp, vecMul_one, h]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring_nf
  reduce_mod_char

theorem arith {r : ℕ} (h35 : 35 ≤ r) (h50 : r ≤ 50) (c11 : 5 ^ r ≡ 1 [MOD 11])
    (c7 : 5 ^ r ≡ 1 [MOD 7]) : False := by
  unfold Nat.ModEq at c11 c7
  interval_cases r <;> revert c11 c7 <;> decide

theorem three_ne : (3 : ZMod 5) ≠ 0 := by decide

theorem seven_ne : (7 : ZMod 5) ≠ 0 := by decide

/-- The core contradiction, for matrices: an instance of `PrimeGraph.no_comm_mat`. -/
theorem no_comm_mat {U M : Mat} (hU : U ^ 7 = 1) (hM : M ^ 11 = 1) (hc : U * M = M * U)
    (hW : Module.finrank (ZMod 5) (LinearMap.ker (vecMulLinear (phiA M))) = 50)
    (hF : Module.finrank (ZMod 5) (LinearMap.ker (vecMulLinear (U - 1))) ≤ 15) : False := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine CFSG.LeanEval.Ore.PrimeGraph.no_comm_mat (r := 7) (s := 11) (A := phiA M) hU hM
    seven_ne hc (phiA_comm hc.symm) (phiA_comm rfl) ?_ hW hF ?_
  · intro v hv hfix
    have h3 := phiA_fix hfix
    rw [hv] at h3
    rcases smul_eq_zero.1 h3.symm with h | h
    · exact absurd h three_ne
    · exact h
  · intro ρ h1 h2 ⟨c7, c11⟩
    rw [ZMod.card] at c7 c11
    exact arith (by omega) (by omega) c11 c7

/-- The group-level statement: `ρ : G → GL_n(F₅)`, `11 ∥ |G|`, `7 ∥ |G|`, one element `z` of order `7`
with `dim Fix = 15` and one element `t` of order `11` with `dim ker Φa(t) = 50`. Then no element of
order `7` commutes with one of order `11`. -/
theorem no77_abs {G : Type*} [Group G] [Finite G] (ρ : G →* Mat) {t z : G}
    (ht : orderOf t = 11) (hz : orderOf z = 7) (h11 : ¬ 11 ^ 2 ∣ Nat.card G)
    (h7 : ¬ 7 ^ 2 ∣ Nat.card G) (hdz : Module.finrank (ZMod 5) (fixS ρ z) = 15)
    (hW : Module.finrank (ZMod 5) (LinearMap.ker (vecMulLinear (phiA (ρ t)))) = 50) :
    ∀ u w : G, orderOf u = 7 → orderOf w = 11 → u * w ≠ w * u := by
  intro u w hu hw hc
  have hp11 : Nat.Prime 11 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  obtain ⟨x, k, hk0, hk11, hx⟩ :=
    CFSG.LeanEval.Ore.exists_conj_eq_pow hp11 (ht ▸ orderOf_dvd_natCard t) h11 ht hw
  set u' := x * u * x⁻¹ with hu'
  have hc' : u' * t ^ k = t ^ k * u' := by
    rw [← hx, hu']
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc u w, hc, mul_assoc]
  have hcop : Nat.Coprime k (orderOf t) := by
    rw [ht, Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hp11).2 (fun hd => by
      have := Nat.le_of_dvd hk0 hd; omega)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  have hct : u' * t = t * u' := by
    have := ((show Commute u' (t ^ k) from hc').pow_right m).eq
    rwa [hm] at this
  have hou' : orderOf u' = 7 := by
    have := orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective u
    rw [← hu]; exact this
  have hU : ρ u' ^ 7 = 1 := by rw [← map_pow, ← hou', pow_orderOf_eq_one, map_one]
  have hM : ρ t ^ 11 = 1 := by rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have hUM : ρ u' * ρ t = ρ t * ρ u' := by rw [← map_mul, ← map_mul, hct]
  have hker : LinearMap.ker (vecMulLinear (ρ u' - 1)) = fixS ρ u' := by
    ext v
    rw [LinearMap.mem_ker, vecMulLinear_apply, mem_fixS, vecMul_sub, vecMul_one, sub_eq_zero]
  have hF : Module.finrank (ZMod 5) (LinearMap.ker (vecMulLinear (ρ u' - 1))) ≤ 15 := by
    rw [hker, finrank_fixS_of_order ρ hp7 h7 hz hou', hdz]
  exact no_comm_mat hU hM hUM hW hF

end CFSG.LeanEval.Ore.Ly77
