module

public import LeanEval.DirichletWeyl.WeylBoundDraft.IntervalPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCoordinateAutomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspHorizontalPoincare
open CuspScaling CuspNebentypus RationalCuspAtlas KloostermanCosets
open CongruenceSubgroup MeasureTheory
variable {q : ℕ} [NeZero q]

/-- Actual horizontal coordinate on the upper half-plane at positive height. -/
def point (x y : ℝ) (hy : 0 < y) : UpperHalfPlane := ⟨⟨x,y⟩,hy⟩

/-- The original automorphic function in its width-normalized cusp chart. -/
def line (F : UpperHalfPlane → ℂ) (σ : SL2) (y : ℝ) (hy : 0 < y) (x : ℝ) : ℂ :=
  F (scaling q σ • point x y hy)

theorem point_one (y : ℝ) (hy : 0 < y) : point 1 y hy = (1:ℝ) +ᵥ point 0 y hy := by
  apply UpperHalfPlane.ext
  simp [point,Complex.ext_iff]

theorem endpoint (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (σ : SL2) (y : ℝ) (hy : 0 < y) :
    line (q := q) F σ y hy 1 = multiplier χ σ * line (q := q) F σ y hy 0 := by
  change F (scaling q σ • point 1 y hy) = _
  rw [point_one]
  exact CuspCoordinateAutomorphy.quasiperiodic χ hF σ (point 0 y hy)

/-- The mode-sensitive constant retains every singular and nonsingular cusp. -/
def constant (χ : DirichletCharacter ℂ q) (σ : SL2) : ℝ := by
  classical
  exact if Singular χ σ then 4 else IntervalPoincare.twistConstant (multiplier χ σ)

theorem constant_nonneg (χ : DirichletCharacter ℂ q) (σ : SL2) : 0 ≤ constant χ σ := by
  unfold constant
  split_ifs
  · norm_num
  · exact IntervalPoincare.twistConstant_nonneg _

/-- One uniform finite constant for the complete rational cusp atlas. -/
def atlasConstant (χ : DirichletCharacter ℂ q) : ℝ := ∑ i : Orbits q, constant χ (matrix i)

theorem constant_le_atlas (χ : DirichletCharacter ℂ q) (i : Orbits q) :
    constant χ (matrix i) ≤ atlasConstant χ := by
  exact Finset.single_le_sum (fun j _ => constant_nonneg χ (matrix j)) (Finset.mem_univ i)

theorem atlasConstant_nonneg (χ : DirichletCharacter ℂ q) : 0 ≤ atlasConstant χ :=
  Finset.sum_nonneg (fun i _ => constant_nonneg χ (matrix i))

/-- Actual horizontal zero modes are required only at singular character cusps. -/
def ZeroMode (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ) : Prop :=
  ∀ i : Orbits q, Singular χ (matrix i) → ∀ y : ℝ, ∀ hy : 0 < y,
    (∫ x in (0:ℝ)..1, line (q := q) F (matrix i) y hy x) = 0

/-- The genuine one-cusp horizontal Poincaré inequality, with no discarded mode. -/
theorem horizontal (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (σ : SL2) (y : ℝ) (hy : 0 < y)
    (hs : ContDiff ℝ 1 (line (q := q) F σ y hy))
    (hm : Singular χ σ → (∫ x in (0:ℝ)..1, line (q := q) F σ y hy x) = 0) :
    (∫ x in (0:ℝ)..1, ‖line (q := q) F σ y hy x‖^2) ≤
      constant χ σ * ∫ x in (0:ℝ)..1, ‖deriv (line (q := q) F σ y hy) x‖^2 := by
  unfold constant
  split_ifs with hsing
  · exact IntervalPoincare.zero_mean hs (hm hsing)
  · exact IntervalPoincare.quasiperiodic hs ((nonsingular_iff χ σ).mp hsing) (endpoint χ F hF σ y hy)

/-- The same fixed constant applies at every genuine rational cusp. -/
theorem horizontal_atlas (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (hm : ZeroMode χ F) (i : Orbits q) (y : ℝ) (hy : 0 < y)
    (hs : ContDiff ℝ 1 (line (q := q) F (matrix i) y hy)) :
    (∫ x in (0:ℝ)..1, ‖line (q := q) F (matrix i) y hy x‖^2) ≤
      atlasConstant χ * ∫ x in (0:ℝ)..1, ‖deriv (line (q := q) F (matrix i) y hy) x‖^2 := by
  have hp := horizontal χ F hF (matrix i) y hy hs (fun h => hm i h y hy)
  apply hp.trans
  apply mul_le_mul_of_nonneg_right (constant_le_atlas χ i)
  exact intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun x => sq_nonneg _)

end DirichletWeylBound.CuspHorizontalPoincare
