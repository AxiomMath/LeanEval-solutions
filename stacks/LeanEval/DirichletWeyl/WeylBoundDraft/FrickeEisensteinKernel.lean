module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeEisensteinKernel
open Complex MeasureTheory PoincareSeries PoincareFourier KloostermanCosets
open NonholomorphicEisenstein EisensteinKernel EisensteinNonzeroKernel FrickeEisensteinIndex
variable {q : ℕ} [NeZero q]

lemma normSq_shift (d : ℕ) [NeZero d] (a k : ℤ) (x y : ℝ) (hy : 0<y) :
    Complex.normSq ((d:ℂ)*(point x y hy:ℂ)+((a+(d:ℤ)*k:ℤ):ℂ)) =
      (d:ℝ)^2*((x+(a:ℝ)/(d:ℝ)+(k:ℝ))^2+y^2) := by
  have hd : (d:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [Complex.normSq,point]
  field_simp
  ring

lemma phase_shift (d : ℕ) [NeZero d] (a k n : ℤ) (x : ℝ) :
    phase (-(n:ℝ)*x) = phase ((n:ℝ)*(a:ℝ)/(d:ℝ))*
      phase (-(n:ℝ)*(x+(a:ℝ)/(d:ℝ)+(k:ℝ))) := by
  have hp : phase ((n:ℝ)*(a:ℝ)/(d:ℝ))*phase (-(n:ℝ)*(x+(a:ℝ)/(d:ℝ)+(k:ℝ))) =
      phase (-(n:ℝ)*x)*phase ((-(n*k):ℤ):ℝ) := by
    rw [←phase_add,←phase_add]
    congr 1
    push_cast
    ring
  simpa only [phase_int,mul_one] using hp.symm

/-- Finite Fourier coefficient of one primitive row orbit, with the exact q power. -/
def factor (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ)
    (d : Modulus q) (a : (ZMod (d.val:ℕ))ˣ) : ℂ :=
  (q:ℂ)^(-s)*((χ⁻¹)^2) ((d.val:ℕ):ZMod q)*
    ZMod.stdAddChar ((n:ZMod (d.val:ℕ))*(a:ZMod (d.val:ℕ)))

theorem row_factor (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ)
    (d : Modulus q) (a : (ZMod (d.val:ℕ))ˣ) (k : ℤ) (x y : ℝ) (hy : 0<y) :
    PoincareSeries.matrixTerm (χ⁻¹) 0 (heightPower s)
      (FrickeEisensteinRows.representative (indexRow ⟨d,a,k⟩))
      (FrickeMatrix.W q • point x y hy)*phase (-(n:ℝ)*x) =
      factor χ s n d a*powerFourierKernel s (d.val:ℝ) y n
        (x+(lowerRight a:ℝ)/(d.val:ℝ)+(k:ℝ)) := by
  have hc := congrFun (FrickeEisensteinRows.representative_row (indexRow ⟨d,a,k⟩)) 0
  have hd := congrFun (FrickeEisensteinRows.representative_row (indexRow ⟨d,a,k⟩)) 1
  change _ = -((q:ℤ)*(lowerRight a+(d.val:ℤ)*k)) at hc
  change _ = (d.val:ℤ) at hd
  rw [FrickeEisensteinGeometry.matrixTerm χ _ _ _ hc hd]
  simp only [Int.cast_natCast]
  rw [normSq_shift (d.val:ℕ) (lowerRight a) k x y hy]
  have hp : phase ((n:ℝ)*(lowerRight a:ℝ)/(d.val:ℝ)) =
      ZMod.stdAddChar ((n:ZMod (d.val:ℕ))*(a:ZMod (d.val:ℕ))) := by
    rw [←Int.cast_mul,phase_int_div]
    congr 1
    rw [Int.cast_mul,lowerRight_cast]
  rw [phase_shift (d.val:ℕ) (lowerRight a) k n x,hp]
  simp only [factor,powerFourierKernel,powerKernel,point_im]
  ring

/-- The integer translates unfold with the genuine absolutely convergent power-Fourier kernel. -/
theorem hasSum_row_integrals (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1/2<s.re)
    (n : ℤ) (d : Modulus q) (a : (ZMod (d.val:ℕ))ˣ) (y : ℝ) (hy : 0<y) :
    HasSum (fun k : ℤ => ∫ x : ℝ in 0..1,
      PoincareSeries.matrixTerm (χ⁻¹) 0 (heightPower s)
        (FrickeEisensteinRows.representative (indexRow ⟨d,a,k⟩))
        (FrickeMatrix.W q • point x y hy)*phase (-(n:ℝ)*x))
      (factor χ s n d a*∫ v : ℝ, powerFourierKernel s (d.val:ℝ) y n v) := by
  have hd : (d.val:ℝ)≠0 := by exact_mod_cast d.val.ne_zero
  have h := (EisensteinNonzeroFourier.periodized_powerFourierKernel_integrals hs hd hy n
    ((lowerRight a:ℝ)/(d.val:ℝ))).mul_left (factor χ s n d a)
  refine HasSum.congr_fun h (fun k => ?_)
  simp_rw [row_factor]
  exact intervalIntegral.integral_const_mul _ _

end DirichletWeylBound.FrickeEisensteinKernel
