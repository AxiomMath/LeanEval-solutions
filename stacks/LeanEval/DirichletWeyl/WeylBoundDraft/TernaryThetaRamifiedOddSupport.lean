module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddLiftCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaZeroCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddSupport
open UpperHalfPlane Complex MeasureTheory TernaryThetaLattice TernaryTraceZero
open TernaryThetaRamifiedOddFinite TernaryThetaRamifiedOddCoefficient
open TernaryThetaFrequency (index)
open TernaryThetaKernelCoefficient (coefficient)
open TernaryThetaDomainPairing (AllCuspDecay)
variable {q : ℕ}

/-- The actual level-q² quadratic form is the diagonal square modulo the original conductor. -/
lemma quadratic_residue (v : Lattice (q*q)) :
    ((quadratic v.val:ℤ):ZMod q)=(v.val 0:ZMod q)^2 := by
  have hq : (q:ℤ)∣((q*q:ℕ):ℤ) := ⟨q,by push_cast;ring⟩
  have hv : (v.val 2:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hq.trans v.property)
  simp [quadratic,hv]

lemma finite_sq (χ : DirichletCharacter ℂ q) (v : Lattice (q*q)) :
    finite χ v^2=χ ((quadratic v.val:ℤ):ZMod q) := by
  rw [quadratic_residue,map_pow]
  rfl

lemma finite_zero_of_quadratic_value (χ : DirichletCharacter ℂ q) (v : Lattice (q*q))
    (h : χ ((quadratic v.val:ℤ):ZMod q)=0) : finite χ v=0 :=
  sq_eq_zero_iff.mp ((finite_sq χ v).trans h)

/-- On the split norm-one fiber the original finite character is an actual orientation sign. -/
lemma finite_orientation (χ : DirichletCharacter ℂ q) (v : Lattice (q*q))
    (hv : quadratic v.val=1) : finite χ v=1 ∨ finite χ v= -1 := by
  apply sq_eq_one_iff.mp
  rw [finite_sq,hv,Int.cast_one,map_one]

lemma character_zero_of_odd (χ : DirichletCharacter ℂ q) (hχ : χ (-1)= -1) : χ 0=0 := by
  have h := map_mul χ (-1:ZMod q) 0
  simp only [mul_zero,hχ,neg_one_mul] at h
  have h2 : (2:ℂ)*χ 0=0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- No isotropic point survives the actual ramified odd-character test. -/
lemma finite_zero_of_isotropic (χ : DirichletCharacter ℂ q) (hχ : χ (-1)= -1)
    (v : Lattice (q*q)) (hv : quadratic v.val=0) : finite χ v=0 := by
  apply finite_zero_of_quadratic_value χ v
  rw [hv,Int.cast_zero,character_zero_of_odd χ hχ]

lemma quadratic_parameter_index (w : Fin 3→ℤ) :
    quadratic (parameter (q*q) w).val=index (q*q) 0 w := by
  rw [TernaryThetaZeroCoefficient.index_zero_coset]
  simp [quadratic,parameter]
  ring

lemma gaussian_zero_on_zero_fiber (χ : DirichletCharacter ℂ q) (hχ : χ (-1)= -1)
    (w : Fin 3→ℤ) (hw : index (q*q) 0 w=0) (v : ℝ) (z : ℍ) : gaussian χ v w z=0 := by
  have hf := finite_zero_of_isotropic χ hχ (parameter (q*q) w) ((quadratic_parameter_index w).trans hw)
  have ha : χ (w 0:ZMod q)=0 := hf
  simp only [gaussian,ha,zero_mul]

lemma fiberSum_zero (χ : DirichletCharacter ℂ q) (hχ : χ (-1)= -1) (z : ℍ) (v : ℝ) :
    fiberSum χ 0 z v=0 := by
  unfold fiberSum
  have h (w : Fin 3→ℤ) : (if index (q*q) 0 w=0 then gaussian χ v w z else 0)=0 := by
    split_ifs with hw
    · exact gaussian_zero_on_zero_fiber χ hχ w hw v z
    · rfl
  simp only [h,tsum_zero]

variable [NeZero q]

/-- Actual zero Fourier mode vanishes termwise, without discarding a single isotropic orbit. -/
lemma lift_coefficient_zero (χ : DirichletCharacter ℂ q) (hχ : χ (-1)= -1)
    (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 0 (TernaryThetaRamifiedOddLift.lift χ F) v hv=0 := by
  rw [TernaryThetaRamifiedOddLiftCoefficient.coefficient_lift χ F hF hd 0 v hv]
  simp only [fiberSum_zero χ hχ,mul_zero,integral_zero]

end DirichletWeylBound.TernaryThetaRamifiedOddSupport
