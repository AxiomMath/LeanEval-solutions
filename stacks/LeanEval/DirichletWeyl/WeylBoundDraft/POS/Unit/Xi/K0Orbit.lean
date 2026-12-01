module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Lattice

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ X5 leaf K0: the points of `s₀ + R_V` with `Q = 1` as a `Γ₀(N)/±`-orbit

Auxiliary lemmas for `kernelCoeff_s0_orbit`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open HyperbolicQuotient UpperHalfPlane TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open scoped Classical MatrixGroups

/-- Real and imaginary parts of the Möbius action of `SL(2,ℤ)`. -/
theorem sl_smul_re_im (g : SL(2, ℤ)) (z : ℍ) :
    (g • z).im = z.im / ((g 1 0 * z.re + g 1 1 : ℝ) ^ 2 + (g 1 0 * z.im : ℝ) ^ 2) ∧
    (g • z).re = ((g 0 0 * g 1 0 : ℝ) * (z.re ^ 2 + z.im ^ 2) + (g 0 0 * g 1 1 + g 0 1 * g 1 0 : ℝ) * z.re
      + g 0 1 * g 1 1) / ((g 1 0 * z.re + g 1 1 : ℝ) ^ 2 + (g 1 0 * z.im : ℝ) ^ 2) := by
  have hd := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
  have hn : Complex.normSq (UpperHalfPlane.denom (g : GL (Fin 2) ℝ) z) ≠ 0 := by simpa using hd
  have hn' : ((g 1 0 * z.re + g 1 1 : ℝ) ^ 2 + (g 1 0 * z.im : ℝ) ^ 2) ≠ 0 := by
    intro h
    apply hn
    rw [Complex.normSq_apply, ModularGroup.denom_apply]
    simp
    nlinarith [h]
  constructor
  · rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_apply]
    simp
    congr 1
    ring
  · have h1 : ((g • z : ℍ) : ℂ) = (((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ)) /
        (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp
    change ((g • z : ℍ) : ℂ).re = _
    rw [h1, Complex.div_re, Complex.normSq_apply]
    simp
    field_simp
    ring_nf

/-- `δ_z(γ⁻¹ Y₀ γ) = δ_{γ z}(Y₀) = −2x/y` at `γ z`, `Y₀ = (1,0,0)`. -/
theorem delta_conj_inv (g : SL(2, ℤ)) (z : ℍ) :
    delta z (fun i => (((TernaryTraceZero.conjugate g⁻¹ ![1, 0, 0]) i : ℤ) : ℝ)) =
      -2 * (g • z).re / (g • z).im := by
  obtain ⟨him, hre⟩ := sl_smul_re_im g z
  have hy := z.im_pos
  have hn : ((g 1 0 * z.re + g 1 1 : ℝ) ^ 2 + (g 1 0 * z.im : ℝ) ^ 2) ≠ 0 := by
    have := (g • z).im_pos
    rw [him] at this
    intro h
    rw [h, div_zero] at this
    exact lt_irrefl _ this
  rw [him, hre]
  generalize ((g 1 0 * z.re + g 1 1 : ℝ) ^ 2 + (g 1 0 * z.im : ℝ) ^ 2) = D at hn ⊢
  have hinv : ∀ i j, (g⁻¹ : SL(2, ℤ)) i j = (Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℤ)) i j := fun i j => rfl
  simp only [delta, TernaryTraceZero.conjugate, hinv, Matrix.adjugate_fin_two, Complex.normSq_apply]
  simp
  field_simp
  ring

/-- The stabiliser of `Y₀ = (1,0,0)` in `SL(2,ℤ)` is `{±1}`. -/
theorem conjugate_stab (h : SL(2, ℤ)) (hh : TernaryTraceZero.conjugate h ![1, 0, 0] = ![1, 0, 0]) :
    h = 1 ∨ h = -1 := by
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  have h2 := congrFun hh 2
  have hd : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by simpa only [Matrix.det_fin_two] using h.property
  simp [TernaryTraceZero.conjugate] at h0 h1 h2
  have e1 : h 0 1 * h 1 0 = 0 := by linarith
  have e2 : h 0 0 * h 1 1 = 1 := by linarith
  have a1 : h 0 1 = 0 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e2 with h' | h' <;> simp_all
  have a2 : h 1 0 = 0 := by
    rcases h2 with h2 | h2
    · exact h2
    · exfalso; rw [h2] at e2; simp at e2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e2 with h' | h'
  · have : h 1 1 = 1 := by rw [h'] at e2; simpa using e2
    left
    ext i j; fin_cases i <;> fin_cases j <;> simp [h', this, a1, a2]
  · have : h 1 1 = -1 := by rw [h'] at e2; linarith
    right
    ext i j; fin_cases i <;> fin_cases j <;> simp [h', this, a1, a2]

theorem conjugate_neg (g : SL(2, ℤ)) (v : Fin 3 → ℤ) :
    TernaryTraceZero.conjugate (-g) v = TernaryTraceZero.conjugate g v := by
  funext i
  fin_cases i <;> simp [TernaryTraceZero.conjugate] <;> ring

theorem cosetPt_s0 (N : ℕ) [NeZero N] (w : Fin 3 → ℤ) :
    cosetPt N (TernaryThetaAffineIndex.residueIndex N) w =
      fun i => (((coordinate N w).val.val i : ℤ) : ℝ) := by
  rw [← dilate_point, TernaryThetaAffineIndex.point_formula]
  funext i
  fin_cases i <;> simp [TernaryThetaSelectedDilation.dilateVector, coordinate_val, width, period] <;> push_cast <;> ring

theorem quadForm_cast (v : Fin 3 → ℤ) :
    quadForm (fun i => ((v i : ℤ) : ℝ)) = ((TernaryTraceZero.quadratic v : ℤ) : ℝ) := by
  simp [quadForm, TernaryTraceZero.quadratic]

/-- **Orbit reindexing.**  The sum over `s₀ + R_V` of the terms with `Q = 1` is the sum over `Γ₀(N)/±` of the
same function at `γ⁻¹ Y₀ γ`. -/
theorem tsum_s0_orbit (N : ℕ) [NeZero N] (H : (Fin 3 → ℝ) → ℂ) :
    ∃ ψ : effectiveGamma0 N → SL(2, ℤ), (∀ γ, ψ γ ∈ CongruenceSubgroup.Gamma0 N ∧
        effectiveProjection (ψ γ) = γ.val) ∧
      ∑' w : Fin 3 → ℤ, (if quadForm (cosetPt N (TernaryThetaAffineIndex.residueIndex N) w) = 1 then
          H (cosetPt N (TernaryThetaAffineIndex.residueIndex N) w) else 0) =
        ∑' γ : effectiveGamma0 N,
          H (fun i => (((TernaryTraceZero.conjugate (ψ γ)⁻¹ ![1, 0, 0]) i : ℤ) : ℝ)) := by
  choose ψ hψ using fun γ : effectiveGamma0 N => Subgroup.mem_map.mp γ.2
  refine ⟨ψ, fun γ => ⟨(hψ γ).1, (hψ γ).2⟩, ?_⟩
  let f : (Fin 3 → ℤ) → ℂ := fun v =>
    if AffineSplitSelector.selected N v ∧ TernaryTraceZero.quadratic v = 1 then
      H (fun i => ((v i : ℤ) : ℝ)) else 0
  have step1 : ∑' w : Fin 3 → ℤ, (if quadForm (cosetPt N (TernaryThetaAffineIndex.residueIndex N) w) = 1 then
          H (cosetPt N (TernaryThetaAffineIndex.residueIndex N) w) else 0) = ∑' v, f v := by
    have hinj : Function.Injective (fun w => (coordinate N w).val.val) := by
      intro a b h
      exact (coordinate_bijective N).1 (Subtype.ext (Subtype.ext h))
    rw [← hinj.tsum_eq (f := f)]
    · refine tsum_congr fun w => ?_
      have hs := (coordinate N w).property
      simp only [f, cosetPt_s0, quadForm_cast]
      by_cases h : TernaryTraceZero.quadratic (coordinate N w).val.val = 1
      · simp [h, hs]
      · have : ((TernaryTraceZero.quadratic (coordinate N w).val.val : ℤ) : ℝ) ≠ 1 := by
          exact_mod_cast h
        simp [h, this]
    · intro v hv
      by_contra hr
      apply hv
      have hs : ¬ AffineSplitSelector.selected N v := by
        intro hs
        apply hr
        obtain ⟨w, hw⟩ := (coordinate_bijective N).2
          (⟨⟨v, (dvd_mul_left (N : ℤ) 2).trans hs.2.1⟩, hs⟩ : Selected N)
        exact ⟨w, congrArg (fun s : Selected N => s.val.val) hw⟩
      simp [f, hs]
  rw [step1]
  have hmem : ∀ γ : effectiveGamma0 N, AffineSplitSelector.selected N
      (TernaryTraceZero.conjugate (ψ γ)⁻¹ ![1, 0, 0]) ∧
      TernaryTraceZero.quadratic (TernaryTraceZero.conjugate (ψ γ)⁻¹ ![1, 0, 0]) = 1 := by
    intro γ
    refine ⟨AffineSplitSelector.conjugate N ⟨_, inv_mem (hψ γ).1⟩ _ (AffineSplitSelector.diagonal N), ?_⟩
    rw [TernaryTraceZero.quadratic_conjugate]
    simp [TernaryTraceZero.quadratic]
  have hinj : Function.Injective
      (fun γ : effectiveGamma0 N => TernaryTraceZero.conjugate (ψ γ)⁻¹ ![1, 0, 0]) := by
    intro γ γ' h
    have h1 : TernaryTraceZero.conjugate ((ψ γ')⁻¹⁻¹ * (ψ γ)⁻¹) ![1, 0, 0] = ![1, 0, 0] := by
      rw [TernaryTraceZero.conjugate_mul, inv_inv]
      have h' : TernaryTraceZero.conjugate (ψ γ)⁻¹ ![1, 0, 0] =
          TernaryTraceZero.conjugate (ψ γ')⁻¹ ![1, 0, 0] := h
      rw [h', ← TernaryTraceZero.conjugate_mul]
      simp [TernaryTraceZero.conjugate_one]
    have h2 : effectiveProjection ((ψ γ')⁻¹⁻¹ * (ψ γ)⁻¹) = 1 := by
      rw [effectiveProjection_eq_one_iff]
      exact conjugate_stab _ h1
    rw [map_mul, map_inv, map_inv, map_inv, (hψ γ).2, (hψ γ').2, inv_inv, mul_inv_eq_one] at h2
    exact Subtype.ext h2.symm
  rw [← hinj.tsum_eq (f := f)]
  · refine tsum_congr fun γ => ?_
    simp only [f]
    rw [if_pos (hmem γ)]
  · intro v hv
    by_contra hr
    apply hv
    have hc : ¬ (AffineSplitSelector.selected N v ∧ TernaryTraceZero.quadratic v = 1) := by
      rintro ⟨hs, hq⟩
      apply hr
      obtain ⟨g, hg⟩ := (AffineSplitSelector.selected_iff_orbit N v hq).1 hs
      have hgm : effectiveProjection (g : SL(2, ℤ))⁻¹ ∈ effectiveGamma0 N :=
        Subgroup.mem_map.mpr ⟨_, inv_mem g.2, rfl⟩
      set γ0 : effectiveGamma0 N := ⟨effectiveProjection g.val⁻¹, hgm⟩ with hγ0
      refine ⟨γ0, ?_⟩
      have h2 : effectiveProjection ((ψ γ0) * g.val) = 1 := by
        rw [map_mul, (hψ γ0).2]
        show effectiveProjection g.val⁻¹ * _ = 1
        rw [map_inv, inv_mul_cancel]
      rw [effectiveProjection_eq_one_iff] at h2
      have hc : TernaryTraceZero.conjugate (ψ γ0) v = ![1, 0, 0] := by
        rw [← hg, ← TernaryTraceZero.conjugate_mul]
        rcases h2 with h2 | h2
        · rw [h2, TernaryTraceZero.conjugate_one]
        · rw [h2, conjugate_neg, TernaryTraceZero.conjugate_one]
      have := congrArg (TernaryTraceZero.conjugate (ψ γ0)⁻¹) hc
      rw [← TernaryTraceZero.conjugate_mul, inv_mul_cancel, TernaryTraceZero.conjugate_one] at this
      exact this.symm
    simp only [f]
    rw [if_neg hc]

end DirichletWeylBound.POS.Unit.Xi
