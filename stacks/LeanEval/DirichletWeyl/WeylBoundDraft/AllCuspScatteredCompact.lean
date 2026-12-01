module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnFunctionalEquation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspScatteringMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspScatteredCompact
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspCompactFrequency
open AllCuspColumnFunctionalEquation CompactSmoothL2Tests
open scoped ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma smooth_matrix (i j : SingularCusp χ) :
    ContDiff ℝ ∞ (fun t : ℝ=>AllCuspBoundaryMatrix.matrix χ t i j) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  change ContDiffAt ℝ ∞ (fun t=>AllCuspBoundaryMatrix.patched χ j i (point t)) t
  have h := ((AllCuspBoundaryMatrix.analyticAt_patched χ j i (point_re t).ge (point_ne_one t)).contDiffAt
    (n:=∞)).restrict_scalars ℝ
  apply h.comp t
  unfold point
  exact contDiffAt_const.add (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt)

/-- Multiply genuine compact positive frequency data by a literal reflected scattering entry. -/
def entryAmplitude (i j : SingularCusp χ) (g : positiveSpace) : positiveSpace :=
  ⟨⟨fun t=>AllCuspBoundaryMatrix.matrix χ (-t) i j*g.val.val t,
      ((smooth_matrix χ i j).comp contDiff_neg).mul (smooth g.val),
      (compact g.val).mul_left⟩,by
    intro t ht
    change _*g.val.val t=0
    rw [g.property t ht,mul_zero]⟩

/-- The actual finite reflected scattering transform stays in compact positive smooth amplitudes. -/
def scattered (g : SingularCusp χ→positiveSpace) (i : SingularCusp χ) : positiveSpace :=
  ∑ j : SingularCusp χ,entryAmplitude χ i j (g j)

lemma scattered_apply (g : SingularCusp χ→positiveSpace) (i : SingularCusp χ) (t : ℝ) :
    (scattered χ g i).val.val t=∑ j : SingularCusp χ,AllCuspBoundaryMatrix.matrix χ (-t) i j*(g j).val.val t := by
  simp only [scattered,Submodule.coe_sum,Finset.sum_apply,entryAmplitude]

lemma data_ae (g : SingularCusp χ→positiveSpace) (i : SingularCusp χ) :
    ((AllCuspPositiveL2Data.data χ g i).val : ℝ→ℂ)=ᵐ[volume] (g i).val.val :=
  CompactSmoothL2Tests.toLp_ae (g i).val

/-- The already constructed actual scattering contraction agrees with this genuine compact
amplitude transform, without any norm-preservation or completeness hypothesis. -/
lemma operator_data (hχ : χ^2≠1) (g : SingularCusp χ→positiveSpace) :
    AllCuspScatteringContraction.operator χ hχ (AllCuspPositiveL2Data.data χ g)=
      AllCuspPositiveL2Data.data χ (scattered χ g) := by
  apply (WithLp.ofLp_injective 2)
  funext i
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [AllCuspScatteringMultiplier.operator_ae χ hχ (AllCuspPositiveL2Data.data χ g) i,
    data_ae χ (scattered χ g) i,ae_all_iff.mpr (fun j=>data_ae χ g j)] with t ho hs hg
  rw [ho,hs,scattered_apply]
  exact Finset.sum_congr rfl (fun j _=>congrArg (fun c=>AllCuspBoundaryMatrix.matrix χ (-t) i j*c) (hg j))

end DirichletWeylBound.AllCuspScatteredCompact
