module

public import CFSG.LieType.Ree.SmallReeFieldPowers
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.GroupTheory.Index

/-!
# Arithmetic of `GF(3^(2a+1))`

Square and unit facts about `K` with `|K| = 3^(2a+1)`: `-1` is not a square (`3^(2a+1) ≡ 3 mod 4`),
every unit or its negative is a square (`sq_or_neg_sq`), and exponent non-vanishing lemmas used to
find torus elements `s ≠ ±1` with prescribed non-fixed behaviour.
-/

public section
namespace CFSG.LeanEval.Ore

open CFSG.LieType.Ree

variable {a : ℕ} {K : Type} [Field K] [Finite K]

theorem card_three_pow_mod4 (a : ℕ) : 3 ^ (2 * a + 1) % 4 = 3 := by
  have h : 9 ^ a % 4 = 1 := by rw [Nat.pow_mod]; norm_num
  have : 3 ^ (2 * a + 1) = 3 * 9 ^ a := by rw [pow_succ, pow_mul]; norm_num; ring
  omega

theorem neg_one_not_isSquare (hK : Nat.card K = 3 ^ (2 * a + 1)) : ¬ IsSquare (-1 : K) := by
  haveI := Fintype.ofFinite K
  intro h
  have := FiniteField.isSquare_neg_one_iff.1 h
  apply this
  rw [← Nat.card_eq_fintype_card, hK, card_three_pow_mod4]

theorem sq_or_neg_sq (hK : Nat.card K = 3 ^ (2 * a + 1)) (x : Kˣ) :
    ∃ m : Kˣ, x = m ^ 2 ∨ x = -1 * m ^ 2 := by
  classical
  haveI := Fintype.ofFinite K
  by_cases hx : IsSquare (x : K)
  · obtain ⟨r, hr⟩ := hx
    have hr0 : r ≠ 0 := by
      rintro rfl; simp at hr
    refine ⟨Units.mk0 r hr0, Or.inl (Units.ext ?_)⟩
    simp [hr, sq]
  · have h1 : quadraticChar K (x : K) = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hx
    have h2 : quadraticChar K (-1 : K) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.2 (neg_one_not_isSquare hK)
    have h3 : quadraticChar K (-(x : K)) = 1 := by
      rw [show -(x : K) = (-1) * x by ring, map_mul, h1, h2]; norm_num
    have hx0 : -(x : K) ≠ 0 := neg_ne_zero.2 x.ne_zero
    obtain ⟨r, hr⟩ := (quadraticChar_one_iff_isSquare hx0).1 h3
    have hr0 : r ≠ 0 := by
      rintro rfl; apply hx0; simpa using hr
    refine ⟨Units.mk0 r hr0, Or.inr (Units.ext ?_)⟩
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val, Units.val_mk0]
    linear_combination -hr

theorem sq_mem_range_phi [CharP K 3] (hK : Nat.card K = 3 ^ (2 * a + 1)) (m : Kˣ) :
    ∃ s : Kˣ, s ^ (1 - (3 ^ a : ℤ)) = m ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcard⟩ := small_Ree_field_power_identities a K hK
  let φ : Kˣ →* Kˣ := zpowGroupHom (1 - (3 ^ a : ℤ))
  let H : Subgroup Kˣ := φ.range
  let sq : Kˣ →* Kˣ := powMonoidHom 2
  let Sq : Subgroup Kˣ := sq.range
  have hodd : Odd (3 ^ a : ℤ) := Odd.pow (by decide)
  have hHSq : H ≤ Sq := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨k, hk⟩ := hodd
    refine ⟨s ^ (-k), ?_⟩
    show (s ^ (-k)) ^ 2 = s ^ (1 - (3 ^ a : ℤ))
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast; omega
  have hcardH : Nat.card H = (3 ^ (2 * a + 1) - 1) / 2 := by
    have : Nat.card H = Nat.card (Set.range fun s : Kˣ => s ^ (1 - (3 ^ a : ℤ))) := rfl
    rw [this, hcard]
  have hcardU : Nat.card Kˣ = 3 ^ (2 * a + 1) - 1 := by rw [Nat.card_units, hK]
  have hker : 2 ≤ Nat.card sq.ker := by
    have hne : (-1 : Kˣ) ∈ sq.ker := by
      show (-1 : Kˣ) ^ 2 = 1
      simp
    have h1 : (-1 : Kˣ) ≠ 1 := by
      intro h
      have h' := congrArg Units.val h
      simp only [Units.val_neg, Units.val_one] at h'
      have h2 : (2 : K) = 0 := by linear_combination -h'
      have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
      have : (1 : K) = 0 := by linear_combination h3 - h2
      exact one_ne_zero this
    have hne1 : sq.ker ≠ ⊥ := fun h => h1 (by
      have := hne; rw [h] at this; simpa using this)
    have hpos : 0 < Nat.card sq.ker := Nat.card_pos
    have hne2 : Nat.card sq.ker ≠ 1 := fun h => hne1 (Subgroup.card_eq_one.1 h)
    omega
  have hSq : Nat.card Sq ≤ (3 ^ (2 * a + 1) - 1) / 2 := by
    have := Subgroup.card_ker_mul_card_range sq
    rw [hcardU] at this
    have h2 : 2 * Nat.card Sq ≤ 3 ^ (2 * a + 1) - 1 := by
      calc 2 * Nat.card Sq ≤ Nat.card sq.ker * Nat.card Sq := Nat.mul_le_mul_right _ hker
        _ = _ := this
    omega
  have hEq : H = Sq := Subgroup.eq_of_le_of_card_ge hHSq (by rw [hcardH]; exact hSq)
  have hm : m ^ 2 ∈ H := by rw [hEq]; exact ⟨m, rfl⟩
  obtain ⟨s, hs⟩ := hm
  exact ⟨s, hs⟩

theorem sq_eq_one_units (s : Kˣ) (h : s ^ 2 = 1) : s = 1 ∨ s = -1 := by
  have h' : (s : K) * s = 1 := by
    have := congrArg Units.val h
    simpa [sq] using this
  rcases mul_self_eq_one_iff.1 h' with h1 | h1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by simpa using h1))

theorem pow_ne_one_of [CharP K 3] (hK : Nat.card K = 3 ^ (2 * a + 1)) (s : Kˣ) (hs1 : s ≠ 1)
    (hsm : s ≠ -1) :
    (s ^ (2 * 3 ^ a - 1) : Kˣ) ≠ 1 ∧ (s ^ (1 - (3 ^ a : ℤ)) : Kˣ) ≠ 1 ∧ (s ^ 3 ^ a : Kˣ) ≠ 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hg1, hg2, -, -⟩ := small_Ree_field_power_identities a K hK
  have hq1 : s ^ (3 ^ (2 * a + 1) - 1) = 1 := by
    have := pow_card_eq_one' (G := Kˣ) (x := s)
    rwa [Nat.card_units, hK] at this
  refine ⟨fun h => hs1 ?_, fun h => ?_, fun h => hs1 ?_⟩
  · have := (pow_gcd_eq_one.2 ⟨h, hq1⟩)
    rwa [hg1, pow_one] at this
  · have hθ : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have h' : s ^ (3 ^ a - 1) = 1 := by
      have e : (1 - (3 ^ a : ℤ)) = -((3 ^ a - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hθ]; ring
      rw [e, zpow_neg, zpow_natCast, inv_eq_one] at h
      exact h
    have := (pow_gcd_eq_one.2 ⟨h', hq1⟩)
    rw [hg2] at this
    rcases sq_eq_one_units s this with h1 | h1
    · exact hs1 h1
    · exact hsm h1
  · have hcop : Nat.Coprime (3 ^ a) (3 ^ (2 * a + 1) - 1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      intro hd
      have h3 : 3 ∣ 3 ^ (2 * a + 1) := dvd_pow_self 3 (by omega)
      have hpos : 1 ≤ 3 ^ (2 * a + 1) := Nat.one_le_pow _ _ (by norm_num)
      have h31 : 3 ∣ (3 ^ (2 * a + 1) - 1) + 1 := by rwa [Nat.sub_add_cancel hpos]
      have := (Nat.dvd_add_right hd).1 h31
      omega
    have := (pow_gcd_eq_one.2 ⟨h, hq1⟩)
    rwa [hcop, pow_one] at this

end CFSG.LeanEval.Ore
