module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Bridge.EndIndex
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.LocalTate
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.Volcano.Ops

set_option maxSynthPendingDepth 3

/-!
# Every order `ℤ[π] ⊆ O ⊆ O_K` occurs (node L-V, the isogeny volcano)

Kohel's thesis Prop. 21–23; Waterhouse Thm 4.2: from `E` with `End_F(E) = O` of conductor `c`
(relative to `O_K`) and a prime `ℓ ≠ p`: the `ℓ + 1` cyclic subgroups `C ⊂ E[ℓ]` (Frobenius-stable
ones give `F`-rational Vélu quotients `E/C`, TauCeti `Isogeny/Velu`) include descending ones
(`End(E/C) = ℤ + ℓO`) when `ℓ c ∣` the conductor of `ℤ[π]`, and, if `ℓ ∣ c`, exactly one ascending
(`End(E/C) ⊋ O`, index `ℓ`). Uses L10′ (`E[ℓ] ≅ O/ℓ`) and `φ̂ End(E/C) φ ⊆ End(E)`. In terms of
`f = [End : ℤ[π]]`: every `f'` with `f'² ∣ 4q - t²` and `(4q - t²)/f'² ≡ 0, 3 (mod 4)` (i.e. `f'`
divides the conductor of `ℤ[π]`) occurs. (Without `hdisc` the statement is false: `p = 5`, `t = 4`,
`f = 2`.)
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- **Node L-V.** -/
theorem exists_endIndex_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    (hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2)) (f : ℕ) (hf : 0 < f)
    (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2)
    (hdisc : ((4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) / (f : ℤ) ^ 2) % 4 = 0 ∨
      ((4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) / (f : ℤ) ^ 2) % 4 = 3) :
    ∃ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 ∧
      traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) ∧ endIndex y = f := by
  classical
  set t := traceFrob (shortW x.1 x.2) with ht
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hord : ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = t → ∃ _ : (shortW y.1 y.2).IsElliptic,
        (shortW y.1 y.2).IsOrdinary p := by
    intro y hy hty
    haveI := shortW_isElliptic (F := GaloisField p n) h2 y.1 y.2 hy
    refine ⟨this, ?_⟩
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace, hty]
    exact hpt
  -- primes dividing an index (or a square root of a divisor of `N`) are not `p`
  have hNp : ∀ ℓ : ℕ, ℓ.Prime → ∀ g : ℕ, ℓ ∣ g → (g : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 → ℓ ≠ p := by
    rintro ℓ hℓ g hg hgN rfl
    have h1 : (ℓ : ℤ) ∣ 4 * (ℓ : ℤ) ^ n - t ^ 2 :=
      (Dvd.dvd.pow (Int.natCast_dvd_natCast.2 hg) two_ne_zero).trans hgN
    have h3 : (ℓ : ℤ) ∣ 4 * (ℓ : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    have h4 : (ℓ : ℤ) ∣ t ^ 2 := by simpa using dvd_sub h3 h1
    exact hpt (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hℓ) h4)
  -- descend to `endIndex = 1`
  have hdown : ∀ m : ℕ, ∀ y : GaloisField p n × GaloisField p n,
      4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 → traceFrob (shortW y.1 y.2) = t → endIndex y = m →
      ∃ z : GaloisField p n × GaloisField p n, 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0 ∧
        traceFrob (shortW z.1 z.2) = t ∧ endIndex z = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro y hy hty hm
      obtain ⟨hyE, hyO⟩ := hord y hy hty
      obtain ⟨hpos, hdv, -⟩ := endIndex_spec p hp5 n hn y hy (by rw [hty]; exact hpt)
      rw [hty] at hdv
      by_cases hm1 : m = 1
      · exact ⟨y, hy, hty, by rw [hm, hm1]⟩
      obtain ⟨ℓ, hℓ, hℓm⟩ := Nat.exists_prime_and_dvd hm1
      have hℓp : ℓ ≠ p := hNp ℓ hℓ m hℓm (by rw [← hm]; exact hdv)
      obtain ⟨z, hz, htz, hzi⟩ := exists_step_down hp5 hn y hy hyO ℓ hℓ hℓp (by rw [hm]; exact hℓm)
      have hlt : endIndex z < m := by
        have : ℓ * endIndex z = m := by rw [hzi, hm]
        have hz0 : 0 < endIndex z := by
          rcases Nat.eq_zero_or_pos (endIndex z) with h0 | h0
          · rw [h0, mul_zero] at this; omega
          · exact h0
        nlinarith [hℓ.two_le]
      exact ih _ hlt z hz (htz.trans hty) rfl
  -- ascend from `endIndex = 1` to `g`
  have hup : ∀ g : ℕ, 0 < g → (g : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 →
      IsDiscMod ((4 * (p : ℤ) ^ n - t ^ 2) / (g : ℤ) ^ 2) →
      ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = t → endIndex y = 1 →
      ∃ z : GaloisField p n × GaloisField p n, 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0 ∧
        traceFrob (shortW z.1 z.2) = t ∧ endIndex z = g := by
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro hgpos hgd hgD y hy hty hy1
      by_cases hg1 : g = 1
      · exact ⟨y, hy, hty, by rw [hy1, hg1]⟩
      obtain ⟨ℓ, hℓ, hℓg⟩ := Nat.exists_prime_and_dvd hg1
      obtain ⟨h, rfl⟩ := hℓg
      have hgd0 := hgd
      have hgD0 := hgD
      have hℓp : ℓ ≠ p := hNp ℓ hℓ (ℓ * h) (dvd_mul_right _ _) hgd
      have hh0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at hgpos)
      have hhd : (h : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 :=
        (Dvd.intro_left _ (by push_cast; ring : (ℓ : ℤ) ^ 2 * (h : ℤ) ^ 2 = ((ℓ * h : ℕ) : ℤ) ^ 2)).trans hgd
      obtain ⟨k, hk⟩ := hgd
      have hk' : (4 * (p : ℤ) ^ n - t ^ 2) = (h : ℤ) ^ 2 * ((ℓ : ℤ) ^ 2 * k) := by
        rw [hk]; push_cast; ring
      have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      have hh0' : (h : ℤ) ≠ 0 := by exact_mod_cast hh0.ne'
      have hq1 : (4 * (p : ℤ) ^ n - t ^ 2) / ((ℓ * h : ℕ) : ℤ) ^ 2 = k := by
        rw [hk]; push_cast
        exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (mul_ne_zero hℓ0 hh0'))
      have hq2 : (4 * (p : ℤ) ^ n - t ^ 2) / (h : ℤ) ^ 2 = (ℓ : ℤ) ^ 2 * k := by
        rw [hk']; exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hh0')
      have hhD : IsDiscMod ((4 * (p : ℤ) ^ n - t ^ 2) / (h : ℤ) ^ 2) := by
        rw [hq2, mul_comm]
        rw [hk, ← hk] at hgD0
        rw [hq1] at hgD
        exact isDiscMod_mul_sq _ hgD
      obtain ⟨z, hz, htz, hzi⟩ := ih h (by nlinarith [hℓ.two_le]) hh0 ⟨_, hk'⟩ hhD y hy hty hy1
      obtain ⟨hzE, hzO⟩ := hord z hz htz
      obtain ⟨w, hw, htw, hwi⟩ := exists_step_up hp5 hn z hz hzO ℓ hℓ hℓp (by
        unfold UpCond
        rw [hzi, htz, hcard]
        push_cast
        exact ⟨hgd0, hgD0⟩)
      exact ⟨w, hw, htw.trans htz, by rw [hwi, hzi]⟩
  obtain ⟨z, hz, htz, hz1⟩ := hdown _ x hx rfl rfl
  exact hup f hf hdvd hdisc z hz htz hz1


end RamanujanPetersson
