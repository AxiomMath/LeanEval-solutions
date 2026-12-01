module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeSection
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeAdjointAlgebra
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalRationalPullbackL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeL2
open MeasureTheory PrimeHeckeRepresentatives PrimeHeckeCovariance PrimeHeckeAction PrimeHeckeSection
open CompactQuotientL2 HyperbolicQuotient
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q]

/-- A genuine rational branch restricted to the full original automorphic domain. -/
def branch (χ : DirichletCharacter ℂ q) (i : Index p) (F : DomainL2 q) : DomainL2 q :=
  (OriginalRationalPullbackL2.memLp χ (rational p i) F).toLp
    (OriginalRationalPullbackL2.pullback χ (rational p i) F)

lemma branch_ae (χ : DirichletCharacter ℂ q) (i : Index p) (F : DomainL2 q) :
    branch p χ i F =ᵐ[volume.restrict (gamma0Domain q)]
      (fun z => CuspidalZeroMode.representative χ F (real p i • z)) :=
  (OriginalRationalPullbackL2.memLp χ (rational p i) F).coeFn_toLp

lemma norm_branch_le (χ : DirichletCharacter ℂ q) (i : Index p) (F : DomainL2 q) :
    ‖branch p χ i F‖ ≤ ((RationalCommensuratorMass.coefficient q (rational p i):ℝ)+1)*‖F‖ :=
  OriginalRationalPullbackL2.norm_toLp_le χ (rational p i) F

/-- The literal finite normalized prime operator on the original quotient L² space. -/
def value (χ : DirichletCharacter ℂ q) (F : DomainL2 q) : DomainL2 q :=
  (Real.sqrt p : ℂ)⁻¹ • ∑ i : Index p, weight p χ i • branch p χ i F

/-- The actual L² value represents precisely the literal transformed original lift. -/
lemma value_ae (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    value p χ F =ᵐ[volume.restrict (gamma0Domain q)] transformed p χ F := by
  have hb := Filter.eventually_all.mpr (fun i : Index p => branch_ae p χ i F)
  have hw := Filter.eventually_all.mpr (fun i : Index p => Lp.coeFn_smul (weight p χ i) (branch p χ i F))
  filter_upwards [Lp.coeFn_smul (Real.sqrt p : ℂ)⁻¹ (∑ i : Index p, weight p χ i • branch p χ i F),
    Lp.coeFn_finsetSum Finset.univ (fun i : Index p => weight p χ i • branch p χ i F),hb,hw]
    with z hs hu hb hw
  change _ = (Real.sqrt p : ℂ)⁻¹*∑ i : Index p, weight p χ i*CuspidalZeroMode.representative χ F (real p i • z)
  change ((Real.sqrt p : ℂ)⁻¹ • ∑ i : Index p, weight p χ i • branch p χ i F : DomainL2 q) z=_
  rw [hs]
  simp only [Pi.smul_apply,smul_eq_mul] at hu ⊢
  rw [hu]
  simp only [Finset.sum_apply] at hu
  simp only [Finset.sum_apply,hw,Pi.smul_apply,smul_eq_mul,hb]

lemma memLp_transformed (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    MemLp (transformed p χ F) 2 (volume.restrict (gamma0Domain q)) :=
  (memLp_congr_ae (value_ae p χ F)).mp (Lp.memLp (value p χ F))

lemma value_add (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) :
    value p χ (F+G)=value p χ F+value p χ G := by
  apply Lp.ext
  filter_upwards [value_ae p χ (F+G),value_ae p χ F,value_ae p χ G,
    (transformed_add p χ F G).filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
    Lp.coeFn_add (value p χ F) (value p χ G)] with z hfg hf hg ht ha
  simp only [Pi.add_apply] at ht ha
  rw [hfg,ha,hf,hg]
  exact ht

lemma value_smul (χ : DirichletCharacter ℂ q) (c : ℂ) (F : DomainL2 q) :
    value p χ (c • F)=c • value p χ F := by
  apply Lp.ext
  filter_upwards [value_ae p χ (c • F),value_ae p χ F,
    (transformed_smul p χ c F).filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
    Lp.coeFn_smul c (value p χ F)] with z hcf hf ht ha
  simp only [Pi.smul_apply] at ht ha
  rw [hcf,ha,hf]
  exact ht

/-- An explicit finite bound from actual commensurator indices, independent of the vector and character. -/
def bound (q : ℕ) : ℝ := (Real.sqrt p)⁻¹*
  ∑ i : Index p, ((RationalCommensuratorMass.coefficient q (rational p i):ℝ)+1)

omit [NeZero q] in
lemma bound_nonneg : 0 ≤ bound p q := by
  unfold bound
  positivity

lemma norm_value_le (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    ‖value p χ F‖ ≤ bound p q*‖F‖ := by
  rw [value,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (Real.sqrt p)⁻¹*∑ i : Index p, ‖weight p χ i • branch p χ i F‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt p)⁻¹*∑ i : Index p, ‖branch p χ i F‖ := by
      simp only [norm_smul,PrimeHeckeAdjointAlgebra.norm_weight p hpq,one_mul]
    _ ≤ (Real.sqrt p)⁻¹*∑ i : Index p,
        (((RationalCommensuratorMass.coefficient q (rational p i):ℝ)+1)*‖F‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => norm_branch_le p χ i F))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = bound p q*‖F‖ := by rw [← Finset.sum_mul,bound,mul_assoc]

/-- The continuous complex-linear prime Hecke operator on the ORIGINAL DomainL2. -/
def operator (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q) : DomainL2 q →L[ℂ] DomainL2 q :=
  LinearMap.mkContinuous
    { toFun := value p χ
      map_add' := value_add p χ
      map_smul' := value_smul p χ }
    (bound p q) (norm_value_le p hpq χ)

lemma operator_ae (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    operator p hpq χ F =ᵐ[volume.restrict (gamma0Domain q)] transformed p χ F := value_ae p χ F

lemma norm_operator_le (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q) :
    ‖operator p hpq χ‖ ≤ bound p q :=
  LinearMap.mkContinuous_norm_le _ (bound_nonneg p) _

end DirichletWeylBound.PrimeHeckeL2
