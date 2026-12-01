module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.CuspSplit

set_option maxSynthPendingDepth 3

/-!
# Lattice Gaussian sum of the majorant
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit
open UpperHalfPlane

/-- `Σ_n exp(-c · majorant z (pt n)) ≪ Im z` for `Im z` large, uniformly in `Re z`. -/
theorem CuspParam.sum_exp_majorant (D : CuspParam) {c : ℝ} (hc : 0 < c) :
    ∃ K Y : ℝ, 0 ≤ K ∧ ∀ z : ℍ, Y ≤ z.im →
      Summable (fun n : Fin 3 → ℤ => Real.exp (-c * TernaryThetaMajorant.majorant z (D.pt n))) ∧
      ∑' n : Fin 3 → ℤ, Real.exp (-c * TernaryThetaMajorant.majorant z (D.pt n)) ≤ K * z.im := by
  obtain ⟨δ, hδ, hdisc0⟩ := D.disc
  have hdisc : ∀ r : ℤ × ℤ, D.rP2 r = 0 ∨ δ ≤ |D.rP2 r| := by
    intro r
    have := hdisc0 ![r.1, r.2, 0]
    simpa [CuspParam.rP2] using this
  obtain ⟨e, he, hsep⟩ := sep_rows (c0 := D.p0 0) (c2 := D.p0 2) (h0 := D.f1 0) (h1 := D.f2 0)
    (g0 := D.f1 2) (g1 := D.f2 2) hδ D.det_ne (fun r => hdisc r)
  have hq : 0 < Real.sqrt (c / (2 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
  have hq2 : Real.sqrt (c / (2 * Real.pi)) ^ 2 = c / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  set q := Real.sqrt (c / (2 * Real.pi)) with hqdef
  set Kc : ℝ := (Real.exp (c * e ^ 2) * ∑' j : ℤ, Real.exp (-(c * e ^ 2 / 2) * (j : ℝ) ^ 2)) *
    (Real.exp (c / 2) * ∑' l : ℤ, Real.exp (-(c / 2 / 2) * (l : ℝ) ^ 2)) with hKc
  refine ⟨4 * |Kc| / (D.m * q), max (max 1 (1 / δ)) (q * D.m),
    div_nonneg (by positivity) (mul_pos D.m_pos hq).le, ?_⟩
  intro z hz
  have hy1 : 1 ≤ z.im := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hz
  have hyδ : 1 / δ ≤ z.im := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hz
  have hyq : q * D.m ≤ z.im := (le_max_right _ _).trans hz
  have hy0 : 0 < z.im := by linarith
  have hm := D.m_pos
  have hd : 1 / z.im ≤ δ := by
    rw [div_le_iff₀ hy0]
    rw [div_le_iff₀ hδ] at hyδ
    linarith
  have hb : 0 < c / 2 * z.im ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := tsum_sep_gauss (fun r => D.rP0 r - z.re * D.rP2 r) D.rP2 (a := c)
    (b := c / 2 * z.im ^ 2) (e := e) (d := 1 / z.im) hc hb he (by positivity) (by
      intro r r' hr
      rcases hsep r r' hr with h | ⟨h, h'⟩
      · left; exact hd.trans h
      · right
        refine ⟨h, ?_⟩
        have : D.rP0 r - z.re * D.rP2 r - (D.rP0 r' - z.re * D.rP2 r') = D.rP0 r - D.rP0 r' := by
          unfold CuspParam.rP0 CuspParam.rP2 at *
          rw [h]; ring
        rw [this]; exact h')
  have hbd : c / 2 * z.im ^ 2 * (1 / z.im) ^ 2 = c / 2 := by field_simp
  rw [hbd] at h2
  set W : ℤ × ℤ → ℝ := fun r => Real.exp (-c * (D.rP0 r - z.re * D.rP2 r) ^ 2 -
    c / 2 * z.im ^ 2 * D.rP2 r ^ 2) with hW
  have hWs : Summable W := h1
  have hWb : ∑' r, W r ≤ Kc := h2
  have hWp : ∀ r, 0 ≤ W r := fun r => (Real.exp_pos _).le
  set S : ℤ × ℤ → ℝ := fun r => D.rA r + 2 * z.re * D.rP0 r - z.re ^ 2 * D.rP2 r with hS
  set G : ℤ × ℤ → ℤ → ℝ := fun r k => Real.exp (-Real.pi * (q / z.im) ^ 2 * (S r + k * D.m) ^ 2) with hG
  have hpa : Real.pi * (q / z.im) ^ 2 = c / (2 * z.im ^ 2) := by
    rw [div_pow, hq2]; field_simp
  have hqy : q / z.im * D.m ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hy0]; exact hyq
  have hham : (q / z.im) ^ 2 * D.m ^ 2 ≤ 1 := by
    have h0 : 0 ≤ q / z.im * D.m := by positivity
    calc (q / z.im) ^ 2 * D.m ^ 2 = (q / z.im * D.m) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ h0 hqy
  have hsq : Real.sqrt ((q / z.im) ^ 2) = q / z.im := Real.sqrt_sq (by positivity)
  set B : ℝ := 4 / (D.m * (q / z.im)) with hB
  have hrow : ∀ r, Summable (fun k : ℤ => W r * G r k) ∧ ∑' k : ℤ, W r * G r k ≤ W r * B := by
    intro r
    obtain ⟨g1, g2⟩ := gauss_line (a := (q / z.im) ^ 2) (by positivity) hm hham (S r)
    rw [hsq] at g2
    refine ⟨g1.mul_left _, ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left g2 (hWp r)
  set F : (ℤ × ℤ) × ℤ → ℝ := fun p => W p.1 * G p.1 p.2 with hF
  have hFn : ∀ p, 0 ≤ F p := fun p => mul_nonneg (hWp _) (Real.exp_pos _).le
  have hFs : Summable F := by
    rw [summable_prod_of_nonneg hFn]
    exact ⟨fun r => (hrow r).1, Summable.of_nonneg_of_le (fun r => tsum_nonneg fun _ => hFn _)
      (fun r => (hrow r).2) (hWs.mul_right _)⟩
  have hmaj : ∀ p : (ℤ × ℤ) × ℤ,
      Real.exp (-c * TernaryThetaMajorant.majorant z (D.pt (CuspParam.rowEquiv p))) = F p := by
    intro p
    have hpt : D.pt (CuspParam.rowEquiv p) =
        ![D.rP0 p.1, D.rA p.1 + (p.2 : ℝ) * D.m, D.rP2 p.1] := by
      rw [CuspParam.pt_eq]; simp [CuspParam.rowEquiv]
    rw [hpt, majorant_row]
    simp only [hF, hW, hG, hS]
    rw [← Real.exp_add]
    congr 1
    linear_combination ((D.rA p.1 + 2 * z.re * D.rP0 p.1 - z.re ^ 2 * D.rP2 p.1 + p.2 * D.m) ^ 2) * hpa
  have hfun : (fun n : Fin 3 → ℤ => Real.exp (-c * TernaryThetaMajorant.majorant z (D.pt n))) ∘
      CuspParam.rowEquiv = F := funext hmaj
  have hsum : Summable (fun n : Fin 3 → ℤ => Real.exp (-c * TernaryThetaMajorant.majorant z (D.pt n))) :=
    (CuspParam.rowEquiv.summable_iff).mp (by rw [hfun]; exact hFs)
  refine ⟨hsum, ?_⟩
  rw [← CuspParam.rowEquiv.tsum_eq]
  have : (fun p => Real.exp (-c * TernaryThetaMajorant.majorant z (D.pt (CuspParam.rowEquiv p)))) = F :=
    funext hmaj
  rw [this, hFs.tsum_prod]
  calc ∑' r, ∑' k : ℤ, F (r, k) ≤ ∑' r, W r * B :=
        Summable.tsum_le_tsum (fun r => (hrow r).2) hFs.prod (hWs.mul_right _)
    _ = (∑' r, W r) * B := tsum_mul_right
    _ ≤ |Kc| * B := by
        have hBp : 0 ≤ B := by positivity
        exact mul_le_mul_of_nonneg_right (hWb.trans (le_abs_self _)) hBp
    _ = 4 * |Kc| / (D.m * q) * z.im := by
        rw [hB]; field_simp

end DirichletWeylBound.POS.CuspSplit
