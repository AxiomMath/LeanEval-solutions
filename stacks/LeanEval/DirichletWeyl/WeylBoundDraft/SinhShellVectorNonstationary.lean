module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellNonstationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexDualOscillatoryBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellVectorNonstationary
open SinhShellSignedPhase

/-- Scalar duality transfers the signed nonstationary estimate to genuine vector jets. -/
theorem exists_bound : ∃K : ℝ,1≤K ∧ ∀N : ℕ,∃C : ℝ,0<C ∧
    ∀{E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [CompleteSpace E] [IsScalarTower ℝ ℂ E],
    ∀a : ℝ→E,ContDiff ℝ ∞ a → Function.support a⊆Icc (1/2:ℝ) 2 →
    ∀T b y r A : ℝ,0≤T → |b|=T → r∈Icc (0:ℝ) (1/2) → 0<T*r+|y| → 0≤A →
    (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
    (∀n≤N,∀w∈Icc (1/2:ℝ) 2,‖iteratedFDeriv ℝ n a w‖≤A) →
    ‖∫w : ℝ,Complex.exp ((phase b y r w:ℂ)*I) • a w‖≤C*A/(T*r+|y|)^N := by
  obtain ⟨K,hK,hb⟩ := SinhShellNonstationary.exists_bound
  refine ⟨K,hK,?_⟩
  intro N
  obtain ⟨C,hC,hbound⟩ := hb N
  refine ⟨C,hC,?_⟩
  intro E _ _ _ _ a ha hs T b y r A hT hbt hr hH hA hout hj
  have hk : Continuous (fun w=>Complex.exp ((phase b y r w:ℂ)*I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (SinhShellSignedPhase.smooth b y r).continuous).mul_const I)
  have hh := ComplexDualOscillatoryBound.transfer hk isCompact_Icc N
    (C:=C/(T*r+|y|)^N) (by positivity) hA
    (fun g hg hgs B hB hgj=>(hbound g hg hgs T b y r B hT hbt hr hH hB hout hgj).trans_eq (by ring))
    ha hs hj
  exact hh.trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [IsScalarTower ℝ ℂ E]

omit [CompleteSpace E] [IsScalarTower ℝ ℂ E] in
/-- Restoring the exact original phase removes only one unit scalar from the vector integral. -/
lemma norm_original {a : ℝ→E}(hs : Function.support a⊆Icc (1/2:ℝ) 2)
    {r : ℝ}(hr : 0<r)(b y : ℝ) :
    ‖∫w : ℝ,Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I) • a w‖=
      ‖∫w : ℝ,Complex.exp ((phase b y r w:ℂ)*I) • a w‖ := by
  let z : ℂ := Complex.exp (((-2*y*Real.log r:ℝ):ℂ)*I)
  have he (w : ℝ) : Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I) • a w=
      z • (Complex.exp ((phase b y r w:ℂ)*I) • a w) := by
    by_cases ha : a w=0
    · simp only [ha,smul_zero]
    · have hw := hs ha
      have hx : ((SinhResidualPhase.phase (-b) y (r*w):ℝ):ℂ)*I=
          (((-2*y*Real.log r:ℝ):ℂ)*I)+((phase b y r w:ℝ):ℂ)*I := by
        rw [original hr (by linarith only [hw.1] : 1/4≤w)]
        push_cast
        ring
      rw [hx,Complex.exp_add,mul_smul]
  simp_rw [he]
  rw [integral_smul,norm_smul]
  have hz : ‖z‖=1 := by
    dsimp [z]
    rw [Complex.norm_exp]
    simp
  rw [hz,one_mul]

end DirichletWeylBound.SinhShellVectorNonstationary
