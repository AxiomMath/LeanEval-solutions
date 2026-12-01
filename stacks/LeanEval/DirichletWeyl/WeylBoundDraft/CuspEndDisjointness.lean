module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspConjugate
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspEndDisjointness
open Matrix Matrix.SpecialLinearGroup CuspScaling CuspWidthArithmetic CuspConjugate
open CuspStabilizer KloostermanCosets CongruenceSubgroup RationalCuspAtlas OnePoint
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

/-- Equal actual rational cusp orbits have equal atlas indices. -/
theorem index_eq_of_zero (i j : Orbits q) (g : Gamma0 q)
    (hc : ((matrix j)⁻¹ * g.val * matrix i) 1 0 = 0) : i = j := by
  have h := (infinity_iff ((matrix j)⁻¹ * g.val * matrix i)).mpr hc
  simp only [map_mul,map_inv,mul_smul,inv_smul_eq_iff] at h
  rw [matrix_infty,matrix_infty] at h
  rw [← representative_orbit i,← representative_orbit j]
  apply Quotient.sound
  refine ⟨⟨mapGL ℝ g.val,⟨g.val,g.property,rfl⟩⟩⁻¹,?_⟩
  apply Subtype.ext
  change (mapGL ℝ g.val)⁻¹ • (representative j).val = (representative i).val
  rw [inv_smul_eq_iff]
  exact h.symm

/-- Two high normalized ends can meet under Gamma0 only at the same genuine cusp. -/
theorem high_ends_index (i j : Orbits q) (g : Gamma0 q) {Y : ℝ} (hY : 1 ≤ Y)
    (z w : UpperHalfPlane) (hz : Y < z.im) (hw : Y < w.im)
    (he : mapGL ℝ g.val • (scaling q (matrix i) • z) = scaling q (matrix j) • w) : i = j := by
  apply index_eq_of_zero i j g
  apply high_im_forces_zero q (matrix i) (matrix j) g.val hY z hz
  have h : normalized q (matrix i) (matrix j) g.val • z = w := by
    simp only [normalized,mul_smul]
    rw [he,inv_smul_smul]
  simpa only [h] using hw

/-- At one cusp the only possible identifications come from its full signed width stabilizer. -/
theorem high_ends_stabilizer (σ : SL(2,ℤ)) (g : Gamma0 q) {Y : ℝ} (hY : 1 ≤ Y)
    (z w : UpperHalfPlane) (hz : Y < z.im) (hw : Y < w.im)
    (he : mapGL ℝ g.val • (scaling q σ • z) = scaling q σ • w) :
    g ∈ stabilizer q σ := by
  rw [mem_stabilizer_iff,← fixes_conjugate_iff,infinity_iff]
  apply high_im_forces_zero q σ σ g.val hY z hz
  have h : normalized q σ σ g.val • z = w := by
    simp only [normalized,mul_smul]
    rw [he,inv_smul_smul]
  simpa only [h] using hw

theorem scaling_conjugates_zpow (σ : SL(2,ℤ)) (n : ℤ) :
    scaling q σ * mapGL ℝ (translation n) * (scaling q σ)⁻¹ =
      mapGL ℝ ((generator q σ)^n).val := by
  have ht : translation n = (translation 1)^n := by simp [translation_eq_T_zpow]
  rw [ht,map_zpow,← conj_zpow,scaling_conjugates]
  simp

theorem translation_smul (n : ℤ) (z : UpperHalfPlane) :
    mapGL ℝ (translation n) • z = (n:ℝ) +ᵥ z := by
  change translation n • z = _
  rw [translation_eq_T_zpow]
  exact UpperHalfPlane.modular_T_zpow_smul z n

/-- The central sign disappears in the actual action, leaving precisely integral translation. -/
theorem stabilizer_coordinates (σ : SL(2,ℤ)) (g : Gamma0 q)
    (hg : g ∈ stabilizer q σ) : ∃ n : ℤ, ∀ z : UpperHalfPlane,
    mapGL ℝ g.val • (scaling q σ • z) = scaling q σ • ((n:ℝ) +ᵥ z) := by
  obtain ⟨n,hn | hn⟩ := (stabilizer_shape q σ g).mp hg
  · refine ⟨n,?_⟩
    intro z
    rw [hn,← scaling_conjugates_zpow,mul_smul,mul_smul,inv_smul_smul,translation_smul]
  · refine ⟨n,?_⟩
    intro z
    have hv : g.val = -((generator q σ)^n).val := by
      rw [hn]
      change (-1:SL(2,ℤ)) * ((generator q σ)^n).val = _
      exact neg_one_mul _
    rw [hv]
    change -((generator q σ)^n).val • (scaling q σ • z) = _
    rw [ModularGroup.SL_neg_smul]
    change mapGL ℝ ((generator q σ)^n).val • (scaling q σ • z) = _
    rw [← scaling_conjugates_zpow,mul_smul,mul_smul,inv_smul_smul,translation_smul]

/-- Half-open horizontal coordinates select one point from each integral-translation orbit. -/
theorem strip_translation_unique (n : ℤ) (z w : UpperHalfPlane)
    (hz0 : 0 ≤ z.re) (hz1 : z.re < 1) (hw0 : 0 ≤ w.re) (hw1 : w.re < 1)
    (he : (n:ℝ) +ᵥ z = w) : z = w := by
  have hre := congrArg UpperHalfPlane.re he
  rw [UpperHalfPlane.vadd_re] at hre
  have hnlo : (-1:ℝ) < n := by linarith
  have hnhi : (n:ℝ) < 1 := by linarith
  have hlo : (-1:ℤ) < n := by exact_mod_cast hnlo
  have hhi : n < 1 := by exact_mod_cast hnhi
  have hn : n = 0 := by omega
  simpa only [hn,Int.cast_zero,zero_vadd] using he

/-- The standard normalized half-open cusp strip. -/
def strip (Y : ℝ) : Set UpperHalfPlane := {z | 0 ≤ z.re ∧ z.re < 1 ∧ Y < z.im}

/-- Exact injectivity, including the central-sign descent, into the genuine Gamma0 quotient. -/
theorem quotient_strip_injective {Y : ℝ} (hY : 1 ≤ Y) :
    Function.Injective (fun x : (Orbits q) × (strip Y) =>
      (⟦scaling q (matrix x.1) • x.2.val⟧ : HyperbolicQuotient.Gamma0Quotient q)) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ he
  obtain ⟨a,ha⟩ := Quotient.exact he.symm
  obtain ⟨g,rfl⟩ := HyperbolicQuotient.gamma0Projection_surjective q a
  change mapGL ℝ g.val • (scaling q (matrix i) • z.val) = scaling q (matrix j) • w.val at ha
  have hij := high_ends_index i j g hY z.val w.val z.property.2.2 w.property.2.2 ha
  subst j
  have hg := high_ends_stabilizer (matrix i) g hY z.val w.val z.property.2.2 w.property.2.2 ha
  obtain ⟨n,hn⟩ := stabilizer_coordinates (matrix i) g hg
  rw [hn] at ha
  have hzw := MulAction.injective (scaling q (matrix i)) ha
  have hval := strip_translation_unique n z.val w.val z.property.1 z.property.2.1
    w.property.1 w.property.2.1 hzw
  exact Prod.ext rfl (Subtype.ext hval)

end DirichletWeylBound.CuspEndDisjointness
