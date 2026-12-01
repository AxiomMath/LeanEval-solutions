module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RealDirichletSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCubicSpectralBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalTwistIdentification

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
local notation "conj" => starRingEnd ℂ
namespace DirichletWeylBound.OriginalMaassCentralReality
open Complex EffectiveNebentypus AutomorphicLaplacian OriginalCubicSpectralBasis
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma normalized_conjugate (b : Basis χ) (i : b.ι) (n : ℕ) (hn : 0<n) :
    conj (OriginalHeckeNormalization.coefficient χ (b.vector i) (b.lam i) (b.he i) n)=
      OriginalHeckeNormalization.coefficient χ (b.vector i) (b.lam i) (b.he i) n := by
  by_cases hρ : OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1=0
  · simp [OriginalHeckeNormalization.coefficient,hρ]
  · have h := OriginalHeckeNormalization.coefficient_real χ (b.vector i) (b.lam i) (b.he i)
      (fun p => b.μ p i) (fun p hp hpq => b.prime p hp hpq i) hρ n hn
    rw [←h,conj_ofReal]

lemma parity_sq (b : Basis χ) (i : b.ι) : (b.parity i:ℂ)^2=1 := by
  rcases b.sign i with h|h <;> rw [h] <;> norm_num

lemma LFunction_reflection (hχ : χ.IsPrimitive) (b : Basis χ) (i : b.ι) (s : ℂ) :
    OriginalTwistCompletion.LFunction χ (b.vector i) (b.lam i) (b.he i) (b.parity i:ℂ) s=
      conj (OriginalTwistCompletion.LFunction χ (b.vector i) (b.lam i) (b.he i) (b.parity i:ℂ) (conj s)) :=
  RealDirichletSeries.reflection
    (OriginalTwistAnalytic.LFunction_differentiable χ (b.vector i) (b.lam i) (b.he i)
      (b.e i).property _ (parity_sq b i))
    (OriginalHeckeNormalization.coefficient χ (b.vector i) (b.lam i) (b.he i))
    (normalized_conjugate b i)
    (fun _s hs => OriginalTwistIdentification.LFunction_eq χ hχ (b.vector i) (b.lam i) (b.he i)
      (b.e i).property (fun p => b.μ p i) (fun p hp hpq => b.prime p hp hpq i)
      (b.parity i:ℂ) (b.reflection i) (b.positive i).le (parity_sq b i) hs) s

lemma central_conjugate (hχ : χ.IsPrimitive) (b : Basis χ) (i : b.ι) :
    conj (b.central i)=b.central i := by
  simpa only [Basis.central,map_div₀,map_one,map_ofNat] using (LFunction_reflection hχ b i (1/2)).symm

lemma central_im (hχ : χ.IsPrimitive) (b : Basis χ) (i : b.ι) : (b.central i).im=0 :=
  Complex.conj_eq_iff_im.mp (central_conjugate hχ b i)

lemma central_eq_real (hχ : χ.IsPrimitive) (b : Basis χ) (i : b.ι) :
    b.central i=((b.central i).re:ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using central_im hχ b i

lemma central_zero_of_rho1_zero (hχ : χ.IsPrimitive) (b : Basis χ) (i : b.ι)
    (hρ : OriginalHeckeCoefficients.coefficient χ (b.vector i) (b.lam i) (b.he i) 1=0) :
    b.central i=0 :=
  (OriginalTwistIdentification.zero_branch χ hχ (b.vector i) (b.lam i) (b.he i)
    (b.e i).property (fun p => b.μ p i) (fun p hp hpq => b.prime p hp hpq i)
    (b.parity i:ℂ) (b.reflection i) hρ).2.2 (1/2)

end DirichletWeylBound.OriginalMaassCentralReality
