module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaShiftedGaussian
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPartialDerivatives

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCosetKernel
open UpperHalfPlane TernaryTraceZero TernaryThetaPolar TernaryThetaDual TernaryThetaDiscriminant
open TernaryThetaCosetArithmetic TernaryGaussianLattice TernaryThetaPartialDerivatives
open TernaryThetaMajorant Set Filter

/-- Actual rational dual matrices embedded in the real tracezero space. -/
def realParameter (N : ℕ) (v : Fin 3→ℤ) : Fin 3→ℝ := fun i => (parameter N v i:ℝ)

lemma realParameter_formula (N : ℕ) (v : Fin 3→ℤ) :
    realParameter N v=![(v 0:ℝ)/2,(v 1:ℝ)/(N:ℝ),(v 2:ℝ)] := by
  funext i
  fin_cases i <;> simp [realParameter,parameter]

/-- The actual coset represented by r, indexed by every original integral lattice point. -/
def point (N : ℕ) (r : Residues N) (w : Fin 3→ℤ) : Fin 3→ℝ :=
  realParameter N (representative N r+scale N w)

lemma point_eq_shift (N : ℕ) [NeZero N] (r : Residues N) (w : Fin 3→ℤ) :
    point N r w=realParameter N (representative N r)+embed (N:ℝ) (real w) := by
  unfold point realParameter
  rw [parameter_add,parameter_scale]
  funext i
  fin_cases i <;> simp [embed,real]

lemma quadratic_realParameter (N : ℕ) (v : Fin 3→ℤ) :
    quadratic (realParameter N v)=((quadratic (parameter N v):ℚ):ℝ) := by
  simp [quadratic,realParameter]

/-- Coset summand with exactly the same Gaussian and phase as the original raw kernel. -/
def term (N : ℕ) (r : Residues N) (z τ : ℍ) (w : Fin 3→ℤ) : ℂ :=
  scalarTerm z τ.re τ.im (point N r w)

lemma norm_term (N : ℕ) (r : Residues N) (z τ : ℍ) (w : Fin 3→ℤ) :
    ‖term N r z τ w‖=Real.exp (-(2*Real.pi*τ.im)*majorant z (point N r w)) := by
  simp [term,scalarTerm,uFactor,vFactor,Complex.norm_exp]
  ring

lemma uniform_bound (N : ℕ) [NeZero N] (r : Residues N)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    ∃b : (Fin 3→ℤ)→ℝ,Summable b ∧ ∀z∈K,∀τ : ℍ,δ≤τ.im → ∀w,‖term N r z τ w‖≤b w := by
  obtain ⟨c,hc,hcK⟩ := TernaryThetaCoercivity.compact_lower hK
  let a := 2*Real.pi*δ*c
  have ha : 0<a := by dsimp [a];positivity
  let d := realParameter N (representative N r)
  refine ⟨(fun w => Real.exp (-a*‖d+embed (N:ℝ) (real w)‖^2)),
    TernaryThetaShiftedGaussian.summable_gaussian N d ha,?_⟩
  intro z hz τ hτ w
  dsimp only [d]
  rw [norm_term,←point_eq_shift]
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left (hcK z hz (point N r w))
    (show 0≤2*Real.pi*δ by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hτ (show 0≤2*Real.pi by positivity))
    (nonneg z (point N r w))
  dsimp [a]
  nlinarith

lemma summable_norm (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    Summable (fun w => ‖term N r z τ w‖) := by
  obtain ⟨b,hb,h⟩ := uniform_bound N r (isCompact_singleton (x:=z)) τ.im_pos
  exact hb.of_nonneg_of_le (fun _ => norm_nonneg _) (h z (mem_singleton z) τ le_rfl)

lemma summable (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) : Summable (term N r z τ) :=
  (summable_norm N r z τ).of_norm

/-- Genuine convergent coset theta series on the computed discriminant group. -/
def raw (N : ℕ) (r : Residues N) (z τ : ℍ) : ℂ := ∑'w,term N r z τ w

/-- Signature-(2,1) normalization, retaining the precise sqrt(Im τ). -/
def normalized (N : ℕ) (r : Residues N) (z τ : ℍ) : ℂ :=
  (Real.sqrt τ.im:ℂ)*raw N r z τ

lemma uniform_convergence (N : ℕ) [NeZero N] (r : Residues N)
    {K : Set ℍ} (hK : IsCompact K) {δ : ℝ} (hδ : 0<δ) :
    TendstoUniformlyOn
      (fun s : Finset (Fin 3→ℤ) => fun p : ℍ×ℍ => ∑w∈s,term N r p.1 p.2 w)
      (fun p => raw N r p.1 p.2) atTop {p | p.1∈K ∧ δ≤p.2.im} := by
  obtain ⟨b,hb,h⟩ := uniform_bound N r hK hδ
  exact tendstoUniformlyOn_tsum hb (fun w p hp => h p.1 hp.1 p.2 hp.2 w)

end DirichletWeylBound.TernaryThetaCosetKernel
