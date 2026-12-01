module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSchwartz
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaEuclideanLattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaInvariant

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddFinite
open UpperHalfPlane TernaryThetaLattice TernaryThetaInvariant TernaryGaussianLattice
open TernaryThetaOddSchwartz TernaryThetaEuclidean TernaryThetaEuclideanLattice
open CongruenceSubgroup
open scoped SchwartzMap

/-- Auxiliary finite test, odd in the integral diagonal entry modulo three. -/
def sign (a : ZMod 3) : ℝ := if a=1 then 1 else if a= -1 then -1 else 0

lemma sign_neg (a : ZMod 3) : sign (-a)= -sign a := by
  have hne : (-1:ZMod 3)≠1 := by decide
  by_cases h1 : a=1
  · subst a;norm_num [sign,hne]
  by_cases hm : a= -1
  · subst a;norm_num [sign,hne]
  simp [sign,h1,hm,neg_eq_iff_eq_neg]

lemma sign_bound (a : ZMod 3) : ‖sign a‖≤1 := by
  unfold sign
  split_ifs <;> norm_num

/-- The genuine odd real Schwartz test in canonical Euclidean coordinates. -/
def euclideanTest (z τ : ℍ) : 𝓢(Space,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)) (test z τ)

lemma euclideanTest_vector (z τ : ℍ) (w : Fin 3 → ℝ) : euclideanTest z τ (vector w)=test z τ w := rfl

lemma summable_test (N : ℕ) [NeZero N] (z τ : ℍ) :
    Summable (fun v : Lattice N => test z τ (real v.val)) := by
  have h := (integerEquiv N).summable_iff.mpr
    (LatticePoisson.summable_periodisation (lattice N) (euclideanTest z τ) 0)
  simp only [Function.comp_def,zero_add,integerEquiv_coe,euclideanTest_vector] at h
  apply (tripleEquiv N).summable_iff.mp
  change Summable (fun v : Fin 3 → ℤ => test z τ (real (TernaryThetaLattice.parameter N v).val))
  convert h using 1
  funext w
  congr 1
  funext i
  fin_cases i <;> simp [TernaryThetaLattice.parameter,TernaryGaussianLattice.real,TernaryThetaPolar.embed]

/-- Concrete finite odd coefficient and concrete odd real Schwartz function. -/
def term {N : ℕ} (z τ : ℍ) (v : Lattice N) : ℂ :=
  (sign (v.val 0:ZMod 3):ℂ)*test z τ (real v.val)

lemma summable_term (N : ℕ) [NeZero N] (z τ : ℍ) : Summable (term (N:=N) z τ) := by
  apply Summable.of_norm
  apply (summable_test N z τ).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro v
  rw [term,norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (sign_bound _)

def raw (N : ℕ) (z τ : ℍ) : ℂ := ∑'v : Lattice N,term z τ v

/-- Scaling dictated by the degree-one polynomial in the real Weil vector. -/
def normalized (N : ℕ) (z τ : ℍ) : ℂ := (τ.im:ℂ)*raw N z τ

def reflection (N : ℕ) : Lattice N ≃ Lattice N where
  toFun v := ⟨![-v.val 0,v.val 1,v.val 2],v.property⟩
  invFun v := ⟨![-v.val 0,v.val 1,v.val 2],v.property⟩
  left_inv v := by apply Subtype.ext;funext i;fin_cases i <;> simp
  right_inv v := by apply Subtype.ext;funext i;fin_cases i <;> simp

lemma real_reflection (N : ℕ) (v : Lattice N) :
    real (reflection N v).val=TernaryThetaSourceReflection.sigma (real v.val) := by
  change real ![-v.val 0,v.val 1,v.val 2]=_
  funext i
  fin_cases i <;> simp [TernaryGaussianLattice.real,TernaryThetaSourceReflection.sigma]

lemma term_reflection (N : ℕ) (z τ : ℍ) (v : Lattice N) :
    term (J • z) τ (reflection N v)= -term z τ v := by
  rw [term,real_reflection,test_sigma]
  change (sign ((-v.val 0:ℤ):ZMod 3):ℂ)*_= -_
  rw [Int.cast_neg,sign_neg,Complex.ofReal_neg,neg_mul]
  rfl

/-- A genuine absolutely convergent theta series with the needed odd source parity. -/
lemma raw_reflection (N : ℕ) (z τ : ℍ) : raw N (J • z) τ= -raw N z τ := by
  unfold raw
  rw [←(reflection N).tsum_eq (fun v => term (J • z) τ v)]
  simp_rw [term_reflection,tsum_neg]

lemma normalized_reflection (N : ℕ) (z τ : ℍ) : normalized N (J • z) τ= -normalized N z τ := by
  simp only [normalized,raw_reflection,mul_neg]

lemma sign_action {N : ℕ} (g : Gamma0 N) (hg : g.val∈Gamma 3) (v : Lattice N) :
    sign ((action g v).val 0:ZMod 3)=sign (v.val 0:ZMod 3) := by
  have h := Gamma_mem.mp hg
  congr 1
  change ((TernaryTraceZero.conjugate g.val v.val 0:ℤ):ZMod 3)=_
  simp [TernaryTraceZero.conjugate,h.1,h.2.1,h.2.2.1,h.2.2.2]

lemma term_action {N : ℕ} (g : Gamma0 N) (hg : g.val∈Gamma 3) (z τ : ℍ) (v : Lattice N) :
    term (g.val • z) τ (action g v)=term z τ v := by
  rw [term,sign_action g hg]
  have hv : real (action g v).val=TernaryTraceZero.conjugate (realMatrix g.val) (real v.val) :=
    real_conjugate g.val v.val
  rw [hv,←realMatrix_smul,test_invariant]
  rfl

/-- The finite correction retains actual source automorphy on Γ₀(N)∩Γ(3). -/
lemma raw_invariant {N : ℕ} (g : Gamma0 N) (hg : g.val∈Gamma 3) (z τ : ℍ) :
    raw N (g.val • z) τ=raw N z τ := by
  unfold raw
  rw [←(TernaryThetaLattice.reindex g).tsum_eq (fun v => term (g.val • z) τ v)]
  apply tsum_congr
  intro v
  exact term_action g hg z τ v

end DirichletWeylBound.TernaryThetaOddFinite
