module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspWeightedMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNonquadraticResidue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspWeightedCompactGram
open Classical Complex MeasureTheory AllCuspLogPackets CompactSmoothL2Tests
open AllCuspWeightedMatrix AllCuspCompactSynthesis AllCuspBoundarySpectral
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual compact logarithmic seed, viewed as its canonical Schwartz function. -/
def schwartz (g : space) : SchwartzMap ℝ ℂ := CompactFourierPairing.schwartz g.val (smooth g) (support_bounds g)

lemma angular_schwartz (g : space) (t : ℝ) :
    SchwartzAngularEnergy.transform (schwartz g) t=CompactAngularFourier.transform g t := by
  rw [CompactAngularFourier.transform_eq_fourier,SchwartzAngularEnergy.transform,SchwartzMap.fourier_coe]
  rfl

def weighted (g : space) : SchwartzWeightedL2.H := SchwartzWeightedL2.value (schwartz g)

lemma weighted_ae (g : space) : (weighted g : ℝ→ℂ)=ᵐ[volume]
    fun t=>(SchwartzWeightedL2.weight t:ℂ)*CompactAngularFourier.transform g t := by
  filter_upwards [SchwartzWeightedL2.value_ae (schwartz g)] with t ht
  exact ht.trans (congrArg ((SchwartzWeightedL2.weight t:ℂ)*·) (angular_schwartz g t))

lemma weighted_add (g h : space) : weighted (g+h)=weighted g+weighted h := by
  have he : schwartz (g+h)=schwartz g+schwartz h := by ext t; rfl
  exact (congrArg SchwartzWeightedL2.value he).trans
    (SchwartzWeightedL2.linear.map_add (schwartz g) (schwartz h))

lemma weighted_smul (c : ℂ) (g : space) : weighted (c•g)=c•weighted g := by
  have he : schwartz (c•g)=c•schwartz g := by ext t; rfl
  exact (congrArg SchwartzWeightedL2.value he).trans
    (SchwartzWeightedL2.linear.map_smul c (schwartz g))

def weightedLinear : space→ₗ[ℂ] SchwartzWeightedL2.H where
  toFun := weighted
  map_add' := weighted_add
  map_smul' := weighted_smul

lemma inner_reflected (i j : SingularCusp χ) (g h : space) :
    inner ℂ (AllCuspWeightedMatrix.operator χ i j (weighted g)) (weighted h)=
      ∫ t,reflected χ i j g h t := by
  rw [inner_operator]
  apply integral_congr_ae
  filter_upwards [weighted_ae h,
    (Measure.measurePreserving_neg (volume:Measure ℝ)).quasiMeasurePreserving.ae (weighted_ae g)] with t hh hg
  rw [hh,hg,reflected,map_mul,conj_ofReal]
  simp only [SchwartzWeightedL2.weight,denominator,abs_neg,Complex.ofReal_pow]
  have hn : ((1+|t|:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

lemma inner_diagonal (g h : space) :
    inner ℂ (diagonalOperator (weighted g)) (weighted h)=
      ∫ t,CompactAngularFourier.transform h t*conj (CompactAngularFourier.transform g t) := by
  rw [inner_diagonalOperator]
  apply integral_congr_ae
  filter_upwards [weighted_ae h,weighted_ae g] with t hh hg
  rw [hh,hg,map_mul,conj_ofReal]
  simp only [SchwartzWeightedL2.weight,denominator,Complex.ofReal_pow]
  have hn : ((1+|t|:ℝ):ℂ)≠0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

lemma form_eq_integral (g h : SingularCusp χ→space) :
    form χ (fun i=>weighted (g i)) (fun i=>weighted (h i))=
      ∫ t,diagonal χ g h t+scattering χ g h t := by
  rw [integral_add (integrable_diagonal χ g h) (integrable_scattering χ g h),
    integral_diagonal,integral_scattering]
  simp only [form,inner_reflected,inner_diagonal]

/-- The original compact wave Gram is a continuous form of its genuine weighted Fourier classes. -/
lemma gram (hχ : χ^2≠1) (g h : SingularCusp χ→space) :
    inner ℂ (synthesis χ g) (synthesis χ h)=
      (2*Real.pi)⁻¹ • form χ (fun i=>weighted (g i)) (fun i=>weighted (h i)) := by
  rw [form_eq_integral]
  exact AllCuspNonquadraticResidue.synthesis_gram χ hχ g h

end DirichletWeylBound.AllCuspWeightedCompactGram
