module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspWidthArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspStabilizer
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import Mathlib.NumberTheory.Modular
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspEndDisjointness
public import Mathlib.Topology.Homeomorph.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspCompactCore
open Matrix Matrix.SpecialLinearGroup CuspScaling CuspWidthArithmetic CuspConjugate
open CuspStabilizer CuspEndDisjointness KloostermanCosets CongruenceSubgroup RationalCuspAtlas OnePoint
open scoped MatrixGroups Pointwise
variable {q : ℕ} [NeZero q]

/-- The usual closed modular domain, truncated at actual imaginary height H. -/
def truncated (H : ℝ) : Set UpperHalfPlane := {z | z ∈ ModularGroup.fd ∧ z.im ≤ H}

theorem truncated_compact (H : ℝ) : IsCompact (truncated H) := by
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  let K : Set ℂ := Complex.equivRealProdCLM.toHomeomorph ⁻¹'
    (Set.Icc (-1/2:ℝ) (1/2) ×ˢ Set.Icc (1/2:ℝ) H)
  have hK : IsCompact K :=
    Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have he : UpperHalfPlane.coe '' truncated H = K ∩ {z : ℂ | 1 ≤ Complex.normSq z} := by
    ext z
    constructor
    · rintro ⟨w,⟨hfd,hH⟩,rfl⟩
      have him := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hfd
      have hp := w.im_pos
      refine ⟨⟨?_,⟨?_,hH⟩⟩,hfd.1⟩
      · change (-1/2:ℝ) ≤ w.re ∧ w.re ≤ 1/2
        have h := abs_le.mp hfd.2
        constructor <;> linarith
      · change (1/2:ℝ) ≤ w.im
        nlinarith
    · rintro ⟨⟨hre,him⟩,hn⟩
      have hp : 0 < z.im := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) him.1
      change (-1/2:ℝ) ≤ z.re ∧ z.re ≤ 1/2 at hre
      refine ⟨⟨z,hp⟩,⟨⟨hn,?_⟩,him.2⟩,rfl⟩
      change |z.re| ≤ 1/2
      apply abs_le.mpr
      constructor <;> linarith [hre.1,hre.2]
  rw [he]
  exact hK.inter_right (isClosed_le continuous_const Complex.continuous_normSq)

omit [NeZero q] in
theorem width_le_level (σ : SL(2,ℤ)) : width q σ ≤ q := Nat.div_le_self _ _

/-- Undoing the width dilation divides height by the exact positive integral width. -/
theorem dilation_inverse_im (σ : SL(2,ℤ)) (z : UpperHalfPlane) :
    (mapGL ℝ ((dilation q σ)⁻¹) • z).im = z.im / (width q σ : ℝ) := by
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  have hd : (mapGL ℝ ((dilation q σ)⁻¹)).det = 1 := by simp
  rw [hd]
  simp only [Units.val_one,abs_one,one_mul]
  congr 1
  change Complex.normSq (((((dilation q σ)⁻¹).val 1 0 : ℝ):ℂ) * z +
    ((((dilation q σ)⁻¹).val 1 1 : ℝ):ℂ)) = _
  rw [dilation_inv_matrix]
  simp [Complex.normSq,← pow_two,Real.sq_sqrt (show 0 ≤ (width q σ : ℝ) by positivity)]

/-- An integral representative of the same cusp has precisely this normalized height. -/
theorem same_cusp_height (σ r : SL(2,ℤ)) (g : Gamma0 q)
    (hc : mapGL ℝ g.val • cusp σ = cusp r) (z : UpperHalfPlane) :
    ((scaling q σ)⁻¹ • (mapGL ℝ g.val⁻¹ • (mapGL ℝ r • z))).im = z.im / (width q σ : ℝ) := by
  have hc0 : (σ⁻¹ * g.val⁻¹ * r) 1 0 = 0 := by
    apply (infinity_iff _).mp
    simp only [map_mul,map_inv,mul_smul,inv_smul_eq_iff]
    exact hc.symm
  obtain ⟨n,hn | hn⟩ := (triangular_iff _).mp hc0
  all_goals
    have he : (scaling q σ)⁻¹ * mapGL ℝ g.val⁻¹ * mapGL ℝ r =
        mapGL ℝ ((dilation q σ)⁻¹) * mapGL ℝ (σ⁻¹ * g.val⁻¹ * r) := by
      simp only [scaling,map_mul,map_inv]
      group
    rw [← mul_smul,← mul_smul,he,mul_smul,dilation_inverse_im,hn]
  · rw [translation_smul,UpperHalfPlane.vadd_im]
  · change (-translation n • z).im / (width q σ : ℝ) = _
    rw [ModularGroup.SL_neg_smul]
    change (mapGL ℝ (translation n) • z).im / (width q σ : ℝ) = _
    rw [translation_smul,UpperHalfPlane.vadd_im]

/-- All translates of all normalized cusp horoballs, with no character restriction. -/
def ends (Y : ℝ) : Set UpperHalfPlane := {z | ∃ i : Orbits q, ∃ g : Gamma0 q,
  ∃ w : UpperHalfPlane, Y < w.im ∧ mapGL ℝ g.val • (scaling q (matrix i) • w) = z}

/-- Every integral cusp has one of the genuine finite atlas representatives. -/
theorem integral_cusp_complete (r : SL(2,ℤ)) :
    ∃ i : Orbits q, ∃ g : Gamma0 q, mapGL ℝ g.val • cusp (matrix i) = cusp r := by
  apply complete
  apply (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (realGroup q)).mpr
  exact isCusp_SL2Z_iff'.mpr ⟨r,rfl⟩

/-- The exact cusp width, before taking a common level-dependent cutoff. -/
theorem above_width_mem_ends {Y : ℝ} (r : SL(2,ℤ)) (i : Orbits q) (g : Gamma0 q)
    (hc : mapGL ℝ g.val • cusp (matrix i) = cusp r)
    (z : UpperHalfPlane) (hz : (width q (matrix i):ℝ) * Y < z.im) :
    mapGL ℝ r • z ∈ ends (q := q) Y := by
  let w := (scaling q (matrix i))⁻¹ • (mapGL ℝ g.val⁻¹ • (mapGL ℝ r • z))
  refine ⟨i,g,w,?_,?_⟩
  · dsimp [w]
    rw [same_cusp_height (matrix i) r g hc]
    exact (lt_div_iff₀ (by exact_mod_cast width_pos q (matrix i))).mpr (by linarith)
  · dsimp [w]
    simp only [smul_inv_smul,map_inv]

theorem above_level_mem_ends {Y : ℝ} (hY : 0 ≤ Y) (r : SL(2,ℤ))
    (z : UpperHalfPlane) (hz : (q:ℝ) * Y < z.im) : mapGL ℝ r • z ∈ ends (q := q) Y := by
  obtain ⟨i,g,hc⟩ := integral_cusp_complete (q := q) r
  apply above_width_mem_ends r i g hc z
  have hw : (width q (matrix i):ℝ) ≤ q := by exact_mod_cast width_le_level (matrix i)
  exact (mul_le_mul_of_nonneg_right hw hY).trans_lt hz

/-- The actual finite family of integral cosets used for modular reduction. -/
abbrev Tiles (q : ℕ) := SL(2,ℤ) ⧸ Gamma0 q

/-- An explicit finite compact union upstairs; all truncations use qY. -/
def coreCover (q : ℕ) (Y : ℝ) : Set UpperHalfPlane :=
  ⋃ a : Tiles q, (mapGL ℝ (Quotient.out a)⁻¹) • truncated ((q:ℝ)*Y)

theorem coreCover_compact (Y : ℝ) : IsCompact (coreCover q Y) := by
  apply isCompact_iUnion
  intro a
  exact (truncated_compact _).image (continuous_const_smul _)

/-- Outside the genuine union of ends, modular reduction lands in the explicit compact cover. -/
theorem outside_ends_compact_cover {Y : ℝ} (hY : 0 ≤ Y) (z : UpperHalfPlane)
    (hz : z ∉ ends (q := q) Y) : ∃ g : Gamma0 q, mapGL ℝ g.val • z ∈ coreCover q Y := by
  obtain ⟨a,ha⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul (Gamma0 q) a
  have hheight : (a • z).im ≤ (q:ℝ)*Y := by
    by_contra hn
    have hin := above_level_mem_ends hY a⁻¹ (a • z) (lt_of_not_ge hn)
    apply hz
    change mapGL ℝ a⁻¹ • (mapGL ℝ a • z) ∈ ends Y at hin
    simpa only [map_inv,inv_smul_smul] using hin
  refine ⟨h⁻¹,Set.mem_iUnion.mpr ⟨(a : Tiles q),?_⟩⟩
  rw [hh]
  refine ⟨a • z,⟨ha,hheight⟩,?_⟩
  change mapGL ℝ (a * h.val)⁻¹ • (mapGL ℝ a • z) = mapGL ℝ (h.val)⁻¹ • z
  simp only [map_mul,map_inv,_root_.mul_inv_rev,mul_smul,inv_smul_smul]

end DirichletWeylBound.CuspCompactCore
