module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Basic

set_option maxSynthPendingDepth 3

/-!
# Riemann–Roch lower bound: archimedean property and separating elements

All places of `F/k` (`trdeg_k F = 1`) are of rank one (`KLOS.Rat.key_dependence`,
`KLOS.Rat.eq_of_le`), hence archimedean; this gives separating elements by the classical
Artin–Whaples argument.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Rat.RR

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem val_add_one_pow_big {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    {z : F} (hz : 1 < v z) {s : ℕ} (hs : 1 ≤ s) : v (1 + z ^ s) = v z ^ s := by
  have : v 1 < v (z ^ s) := by
    rw [map_one, map_pow]; exact one_lt_pow₀ hz (by omega)
  rw [Valuation.map_add_eq_of_lt_right _ this, map_pow]

theorem val_add_one_pow_small {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
    {z : F} (hz : v z < 1) {s : ℕ} (hs : 1 ≤ s) : v (1 + z ^ s) = 1 := by
  have : v (z ^ s) < v 1 := by
    rw [map_one, map_pow]; exact pow_lt_one₀ (zero_le') hz (by omega)
  rw [Valuation.map_add_eq_of_lt_left _ this, map_one]

/-- Archimedean property of a place: if `v g < 1`, `g ≠ 0`, `π ≠ 0` then `v (g^s) < v π` for all
large `s`. (From `KLOS.Rat.key_dependence` and `KLOS.Rat.exists_dep`.) -/
theorem arch (htr : Algebra.trdeg k F = 1) {W : ValuationSubring F} (hW : IsPl k W) {g π : F}
    (hg0 : g ≠ 0) (hg : W.valuation g < 1) (hπ : π ≠ 0) :
    ∃ m : ℕ, ∀ s : ℕ, m ≤ s → W.valuation (g ^ s) < W.valuation π := by
  by_contra h
  push Not at h
  have hπn : ∀ n : ℕ, W.valuation π ≤ W.valuation g ^ n := by
    intro n
    obtain ⟨s, hs, hle⟩ := h n
    rw [map_pow] at hle
    exact hle.trans (pow_le_pow_of_le_one zero_le' hg.le hs)
  obtain ⟨P, hP0, hPe⟩ := KLOS.Rat.exists_dep htr g π
  exact KLOS.Rat.key_dependence (k := k) W.valuation
    (fun a => (W.valuation_le_one_iff _).mpr (hW.2 a)) g π hg0 hg hπ hπn P hP0 hPe

theorem sep_one (htr : Algebra.trdeg k F = 1) {V W : ValuationSubring F} (hV : IsPl k V)
    (hW : IsPl k W) (hne : W ≠ V) :
    ∃ g : F, 1 < V.valuation g ∧ W.valuation g < 1 := by
  have h1 : ¬ V ≤ W := fun h => hne (KLOS.Rat.eq_of_le htr V W hW.1 hV.2 h).symm
  have h2 : ¬ W ≤ V := fun h => hne (KLOS.Rat.eq_of_le htr W V hV.1 hW.2 h)
  obtain ⟨x, hxV, hxW⟩ := Set.not_subset.mp h1
  obtain ⟨y, hyW, hyV⟩ := Set.not_subset.mp h2
  have hx0 : x ≠ 0 := fun h0 => hxW (h0 ▸ W.zero_mem)
  have hy0 : y ≠ 0 := fun h0 => hyV (h0 ▸ V.zero_mem)
  have hxW' : 1 < W.valuation x := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hxW
  have hyV' : 1 < V.valuation y := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hyV
  have hxV' : V.valuation x ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hxV
  have hyW' : W.valuation y ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hyW
  refine ⟨x⁻¹ * y, ?_, ?_⟩
  · rw [map_mul, map_inv₀]
    have hxpos : 0 < V.valuation x := zero_lt_iff.mpr (by simpa using hx0)
    have : 1 ≤ (V.valuation x)⁻¹ := one_le_inv₀ hxpos |>.mpr hxV'
    calc (1 : V.ValueGroup) < V.valuation y := hyV'
      _ = 1 * V.valuation y := (one_mul _).symm
      _ ≤ (V.valuation x)⁻¹ * V.valuation y := by gcongr
  · rw [map_mul, map_inv₀]
    have : (W.valuation x)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hxW'
    calc (W.valuation x)⁻¹ * W.valuation y ≤ (W.valuation x)⁻¹ * 1 := by gcongr
      _ < 1 := by rwa [mul_one]

/-- Separating element: for a place `V` and finitely many places `W ≠ V` there is `z` with a pole
at `V` and a zero at each `W`. (Induction on `S`, `y'^s z/(1+y'^s)` trick.) -/
theorem exists_sep (htr : Algebra.trdeg k F = 1) {V : ValuationSubring F} (hV : IsPl k V)
    (S : Finset (ValuationSubring F)) (hS : ∀ W ∈ S, IsPl k W ∧ W ≠ V) :
    ∃ z : F, 1 < V.valuation z ∧ ∀ W ∈ S, W.valuation z < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨w, hw⟩ : ∃ w, w ∉ V := by
      by_contra hcon
      push Not at hcon
      exact hV.1 (top_unique fun w _ => hcon w)
    exact ⟨w, by rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hw, by simp⟩
  | insert W₀ S hW₀ ih =>
    obtain ⟨z', hz'V, hz'S⟩ := ih (fun W hW => hS W (Finset.mem_insert_of_mem hW))
    obtain ⟨hW₀pl, hW₀ne⟩ := hS W₀ (Finset.mem_insert_self _ _)
    obtain ⟨g, hgV, hgW⟩ := sep_one htr hV hW₀pl hW₀ne
    have hz0 : z' ≠ 0 := by
      rintro rfl; simp at hz'V
    have hg0 : g ≠ 0 := by
      rintro rfl; simp at hgV
    have hgW0 : W₀.valuation g ≠ 0 := by simpa using hg0
    have hgi0 : g⁻¹ ≠ 0 := inv_ne_zero hg0
    -- thresholds
    have hev : ∀ᶠ s : ℕ in Filter.atTop, 1 ≤ s ∧ ∀ W ∈ S,
        W.valuation (z' ^ s) < W.valuation g⁻¹ := by
      rw [Filter.eventually_and, Filter.eventually_all_finset]
      refine ⟨Filter.eventually_ge_atTop 1, fun W hW => ?_⟩
      obtain ⟨m, hm⟩ := arch htr (hS W (Finset.mem_insert_of_mem hW)).1 hz0 (hz'S W hW) hgi0
      exact Filter.eventually_atTop.mpr ⟨m, hm⟩
    obtain ⟨s, hs1, hsS⟩ := hev.exists
    have key : ∀ W ∈ S, W.valuation (z' ^ s) * W.valuation g < 1 := by
      intro W hW
      have := hsS W hW
      rw [map_inv₀] at this
      have hne : W.valuation g ≠ 0 := by
        have : W.valuation g⁻¹ ≠ 0 := by simpa using hgi0
        simpa using this
      have hpos : 0 < W.valuation g := zero_lt_iff.mpr hne
      calc W.valuation (z' ^ s) * W.valuation g < (W.valuation g)⁻¹ * W.valuation g := by
            gcongr
        _ = 1 := inv_mul_cancel₀ hne
    by_cases hc : W₀.valuation z' ≤ 1
    · refine ⟨z' ^ s * g, ?_, ?_⟩
      · rw [map_mul, map_pow]
        calc (1 : V.ValueGroup) < V.valuation g := hgV
          _ = 1 * V.valuation g := (one_mul _).symm
          _ ≤ V.valuation z' ^ s * V.valuation g := by
            gcongr; exact one_le_pow₀ hz'V.le
      · intro W hW
        rcases Finset.mem_insert.mp hW with rfl | hW
        · rw [map_mul, map_pow]
          calc W.valuation z' ^ s * W.valuation g ≤ 1 * W.valuation g := by
                gcongr; exact pow_le_one₀ zero_le' hc
            _ < 1 := by rwa [one_mul]
        · have := key W hW
          rw [map_pow] at this
          rwa [map_mul, map_pow]
    · push Not at hc
      refine ⟨z' ^ s * g * (1 + z' ^ s)⁻¹, ?_, ?_⟩
      · rw [map_mul, map_mul, map_inv₀, val_add_one_pow_big _ hz'V hs1, map_pow]
        have : V.valuation z' ^ s ≠ 0 := pow_ne_zero _ (by simpa using hz0)
        rwa [mul_assoc, mul_comm (V.valuation g), ← mul_assoc, mul_inv_cancel₀ this, one_mul]
      · intro W hW
        rcases Finset.mem_insert.mp hW with rfl | hW
        · rw [map_mul, map_mul, map_inv₀, val_add_one_pow_big _ hc hs1, map_pow]
          have : W.valuation z' ^ s ≠ 0 := pow_ne_zero _ (by simpa using hz0)
          rwa [mul_assoc, mul_comm (W.valuation g), ← mul_assoc, mul_inv_cancel₀ this, one_mul]
        · rw [map_mul, map_mul, map_inv₀, val_add_one_pow_small _ (hz'S W hW) hs1, map_pow]
          have := key W hW
          rw [map_pow] at this
          simpa using this

/-- An element `e ≡ 1 mod t^N V` and `e ∈ t^N W` for the finitely many other places `W`. -/
theorem exists_idem (htr : Algebra.trdeg k F = 1) {V : ValuationSubring F} (hV : IsPl k V)
    (S : Finset (ValuationSubring F)) (hS : ∀ W ∈ S, IsPl k W ∧ W ≠ V) {t : F} (ht0 : t ≠ 0)
    (N : ℕ) :
    ∃ e : F, V.valuation (e - 1) ≤ V.valuation t ^ N ∧ ∀ W ∈ S, W.valuation e ≤ W.valuation t ^ N := by
  obtain ⟨z, hzV, hzS⟩ := exists_sep htr hV S hS
  have hz0 : z ≠ 0 := by
    rintro rfl; simp at hzV
  have htN : t ^ N ≠ 0 := pow_ne_zero _ ht0
  have hzi : V.valuation z⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hzV
  have hev : ∀ᶠ s : ℕ in Filter.atTop, 1 ≤ s ∧ V.valuation ((z⁻¹) ^ s) < V.valuation (t ^ N) ∧
      ∀ W ∈ S, W.valuation (z ^ s) < W.valuation (t ^ N) := by
    rw [Filter.eventually_and, Filter.eventually_and, Filter.eventually_all_finset]
    refine ⟨Filter.eventually_ge_atTop 1, ?_, fun W hW => ?_⟩
    · obtain ⟨m, hm⟩ := arch htr hV (inv_ne_zero hz0) hzi htN
      exact Filter.eventually_atTop.mpr ⟨m, hm⟩
    · obtain ⟨m, hm⟩ := arch htr (hS W hW).1 hz0 (hzS W hW) htN
      exact Filter.eventually_atTop.mpr ⟨m, hm⟩
  obtain ⟨s, hs1, hsV, hsS⟩ := hev.exists
  have hne : 1 + z ^ s ≠ 0 := by
    intro h
    have := val_add_one_pow_big V.valuation hzV hs1
    rw [h, map_zero] at this
    exact pow_ne_zero _ (by simpa using hz0) this.symm
  refine ⟨z ^ s * (1 + z ^ s)⁻¹, ?_, ?_⟩
  · have : z ^ s * (1 + z ^ s)⁻¹ - 1 = -(1 + z ^ s)⁻¹ := by field_simp; ring
    rw [this, Valuation.map_neg, map_inv₀, val_add_one_pow_big _ hzV hs1, ← map_pow, ← map_inv₀,
      ← inv_pow, ← map_pow]
    rw [map_pow] at hsV ⊢
    exact (by simpa [map_pow] using hsV.le)
  · intro W hW
    rw [map_mul, map_inv₀, val_add_one_pow_small _ (hzS W hW) hs1, inv_one, mul_one]
    exact (hsS W hW).le.trans_eq (map_pow _ _ _) |>.trans_eq rfl
end KLOS.Rat.RR

end
