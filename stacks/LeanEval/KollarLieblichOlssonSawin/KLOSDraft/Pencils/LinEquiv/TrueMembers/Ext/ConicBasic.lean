module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicDefs

set_option maxSynthPendingDepth 3

/-!
# Basic valuation theory for normalized places

* `eq_mul_of_rset_eq`: two order functions with the same valuation ring are proportional.
* `eq_of_rset_eq`: a normalized place is determined by its valuation ring.
* `exists_nplace_of_isOrd`: a nontrivial order function is `e` times a normalized place.
* `transcendental_of_ord_ne_zero`: an element of nonzero order is transcendental.
-/

@[expose] public noncomputable section

open KLOS.TrueMembers

namespace KLOS.ConicExt

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

theorem ord_zpow {w : F → ℤ} (hw : IsOrd k w) {a : F} (ha : a ≠ 0) (n : ℤ) :
    w (a ^ n) = n * w a := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, hw.pow ha]
  · rw [zpow_neg, zpow_natCast, hw.inv (pow_ne_zero _ ha), hw.pow ha]; push_cast; ring

theorem mem_rset_iff {w : F → ℤ} {g : F} (hg : g ≠ 0) : g ∈ rset w ↔ 0 ≤ w g := by
  simp [rset, hg]

/-- Two order functions with the same valuation ring are proportional (`w = (w p) · w'`, where
`w' p = 1`). -/
theorem eq_mul_of_rset_eq {w w' : F → ℤ} (hw : IsOrd k w) (hw' : IsOrd k w') {p : F}
    (hp0 : p ≠ 0) (hp : w' p = 1) (hr : rset w = rset w') {g : F} (hg : g ≠ 0) :
    w g = w p * w' g := by
  set n := w' g with hn
  have hpn : p ^ (-n) ≠ 0 := zpow_ne_zero _ hp0
  set h := g * p ^ (-n) with hh
  have hh0 : h ≠ 0 := mul_ne_zero hg hpn
  have hh' : w' h = 0 := by
    rw [hh, hw'.mul hg hpn, ord_zpow hw' hp0, hp]; ring
  have h1 : h ∈ rset w' := (mem_rset_iff hh0).2 (by omega)
  have h2 : h⁻¹ ∈ rset w' := (mem_rset_iff (inv_ne_zero hh0)).2 (by rw [hw'.inv hh0]; omega)
  rw [← hr] at h1 h2
  have e1 := (mem_rset_iff hh0).1 h1
  have e2 := (mem_rset_iff (inv_ne_zero hh0)).1 h2
  rw [hw.inv hh0] at e2
  have hwh : w h = 0 := by omega
  have : g = h * p ^ n := by
    rw [hh, mul_assoc, ← zpow_add₀ hp0]; simp
  rw [this, hw.mul hh0 (zpow_ne_zero _ hp0), ord_zpow hw hp0, hwh]
  ring

theorem eq_of_rset_eq_aux {w w' : F → ℤ} (hw : NPlace k w) (hw' : NPlace k w')
    (hr : rset w = rset w') {g : F} (hg : g ≠ 0) : w g = w' g := by
  obtain ⟨hwo, -, p, hp0, hp⟩ := hw
  obtain ⟨hwo', -, p', hp0', hp'⟩ := hw'
  have T : ∀ {g : F}, g ≠ 0 → w g = w p' * w' g := fun {g} hg => eq_mul_of_rset_eq hwo hwo' hp0' hp' hr hg
  have hpos : 0 < w p' := by
    have h1 : p'⁻¹ ∉ rset w' := by
      rw [mem_rset_iff (inv_ne_zero hp0'), hwo'.inv hp0', hp']; omega
    rw [← hr, mem_rset_iff (inv_ne_zero hp0'), hwo.inv hp0'] at h1
    omega
  have h2 : w p = w p' * w' p := T hp0
  rw [hp] at h2
  have h3 : w p' = 1 := by
    have : w p' ∣ 1 := ⟨w' p, h2⟩
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one this) with h | h <;> omega
  rw [T hg, h3, one_mul]

/-- A normalized place is determined by its valuation ring. -/
theorem eq_of_rset_eq {w w' : F → ℤ} (hw : NPlace k w) (hw' : NPlace k w')
    (hr : rset w = rset w') : w = w' := by
  funext g
  by_cases hg : g = 0
  · rw [hg, hw.2.1, hw'.2.1]
  · exact eq_of_rset_eq_aux hw hw' hr hg

/-- An element of nonzero order is transcendental. -/
theorem transcendental_of_ord_ne_zero {w : F → ℤ} (hw : IsOrd k w) {g : F} (hg0 : g ≠ 0)
    (hg : w g ≠ 0) : Transcendental k g := by
  intro hal
  have key : ∀ {a : F}, a ≠ 0 → IsAlgebraic k a → 0 < w a → False := by
    intro a ha0 hal hpos
    have hint : IsIntegral k a := hal.isIntegral
    have hmem : a⁻¹ ∈ Algebra.adjoin k {a} := hint.inv_mem_adjoin
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hnn : Nn w a := Or.inr hpos.le
    have := Nn.aeval hw hnn q
    have hq' : Polynomial.aeval a q = a⁻¹ := hq
    rw [hq'] at this
    rcases this with h | h
    · exact inv_ne_zero ha0 h
    · rw [hw.inv ha0] at h; omega
  rcases lt_or_gt_of_ne hg with h | h
  · refine key (inv_ne_zero hg0) (IsAlgebraic.inv hal) ?_
    rw [hw.inv hg0]; omega
  · exact key hg0 hal h

/-- A nontrivial order function is a positive multiple of a normalized place with the same ring. -/
theorem exists_nplace_of_isOrd {v : F → ℤ} (hv : IsOrd k v) (hnt : ∃ g : F, g ≠ 0 ∧ v g ≠ 0) :
    ∃ (w : F → ℤ) (e : ℤ), NPlace k w ∧ 0 < e ∧ rset w = rset v ∧
      ∀ g : F, g ≠ 0 → v g = e * w g := by
  classical
  -- a positive value
  have hpos : ∃ n : ℕ, 0 < n ∧ ∃ g : F, g ≠ 0 ∧ v g = n := by
    obtain ⟨g, hg0, hg⟩ := hnt
    rcases lt_or_gt_of_ne hg with h | h
    · refine ⟨(v g⁻¹).toNat, ?_, g⁻¹, inv_ne_zero hg0, ?_⟩ <;> rw [hv.inv hg0] <;> omega
    · exact ⟨(v g).toNat, by omega, g, hg0, by omega⟩
  set d := Nat.find hpos with hd
  obtain ⟨hdpos, p, hp0, hp⟩ := Nat.find_spec hpos
  -- all values are multiples of `d`
  have hdvd : ∀ g : F, g ≠ 0 → (d : ℤ) ∣ v g := by
    intro g hg0
    set q := v g / d with hq
    have hr : v g % d = v g - d * q := by rw [hq]; exact Int.emod_def (v g) d
    set h := g * p ^ (-q) with hh
    have hh0 : h ≠ 0 := mul_ne_zero hg0 (zpow_ne_zero _ hp0)
    have hvh : v h = v g % d := by
      rw [hh, hv.mul hg0 (zpow_ne_zero _ hp0), ord_zpow hv hp0, hp, hr]; ring
    have hlt : v g % d < d := Int.emod_lt_of_pos _ (by exact_mod_cast hdpos)
    have hge : 0 ≤ v g % d := Int.emod_nonneg _ (by exact_mod_cast hdpos.ne')
    by_contra hnd
    have hne : v g % d ≠ 0 := fun h0 => hnd (Int.dvd_of_emod_eq_zero h0)
    have hposr : 0 < (v g % d).toNat := by omega
    have := Nat.find_min hpos (m := (v g % d).toNat) (by omega)
    exact this ⟨hposr, h, hh0, by rw [hvh]; omega⟩
  let w : F → ℤ := fun g => if g = 0 then 0 else v g / d
  have hdz : (0 : ℤ) < d := by exact_mod_cast hdpos
  have hwv : ∀ g : F, g ≠ 0 → v g = d * w g := by
    intro g hg0
    simp only [w, if_neg hg0]
    exact (Int.mul_ediv_cancel' (hdvd g hg0)).symm
  have hwo : IsOrd k w := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b ha hb
      have := hv.mul ha hb
      rw [hwv a ha, hwv b hb, hwv _ (mul_ne_zero ha hb)] at this
      nlinarith
    · intro a b ha hb hab
      have := hv.add ha hb hab
      rw [hwv a ha, hwv b hb, hwv _ hab] at this
      rcases min_cases (d * w a) (d * w b) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at this; have : w a ≤ w (a + b) := by nlinarith
        exact le_trans (min_le_left _ _) this
      · rw [h1] at this; have : w b ≤ w (a + b) := by nlinarith
        exact le_trans (min_le_right _ _) this
    · intro c hc
      have hc' : algebraMap k F c ≠ 0 := by simpa using hc
      simp only [w, if_neg hc', hv.const c hc]; simp
  refine ⟨w, d, ⟨hwo, by simp [w], p, hp0, ?_⟩, hdz, ?_, hwv⟩
  · have := hwv p hp0
    rw [hp] at this
    nlinarith
  · ext g
    simp only [rset, Set.mem_setOf_eq]
    by_cases hg0 : g = 0
    · simp [hg0]
    · simp only [hg0, false_or]
      rw [hwv g hg0]
      constructor <;> intro h <;> nlinarith

end KLOS.ConicExt

end
