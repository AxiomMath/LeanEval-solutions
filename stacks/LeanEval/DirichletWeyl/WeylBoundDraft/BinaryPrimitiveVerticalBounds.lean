module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinVerticalBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryPrimitiveContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaInverseVerticalStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowCriticalGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReciprocalL

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPrimitiveVerticalBounds
open Complex UpperHalfPlane Set
open BinaryPrimitiveContinuation
variable (q : ℕ) [NeZero q]

lemma reciprocal_L_bound (ψ : DirichletCharacter ℂ q) :
    ∃ C : ℝ,0<C ∧ ∀ s : ℂ,1/2≤s.re→1≤|s.im|→
      ‖(ψ.LFunction (2*s))⁻¹‖≤C*(1+|s.im|)^13 := by
  obtain ⟨D,hD,hd⟩ := FiniteRowCriticalGrowth.exists_reciprocal_bound ⟨q,NeZero.pos q⟩ ψ
  let C := D+|rightLineMajorant (3/2)|+1
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro s hs ht
  have hp : 1≤(1+|s.im|)^13 := one_le_pow₀ (by linarith [abs_nonneg s.im])
  by_cases hsu : s.re≤3/4
  · have h := hd s.re s.im hs hsu ht
    have he : (s.re:ℂ)+Complex.I*s.im=s := by apply Complex.ext <;> simp
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [C];linarith [abs_nonneg (rightLineMajorant (3/2))]) (by positivity))
  · have h := ReciprocalL.norm_inv_LFunction_le (by norm_num : (1:ℝ)<3/2) ψ
      (s:=2*s) (by simp;linarith)
    apply h.trans
    have hDC : rightLineMajorant (3/2)≤C := by dsimp [C];linarith [le_abs_self (rightLineMajorant (3/2))]
    exact hDC.trans (le_mul_of_one_le_right hC.le hp)

/-- The actual primitive-theta normalization has only exponential times polynomial reciprocal growth. -/
lemma denominator_bound (ψ : DirichletCharacter ℂ q) :
    ∃ C : ℝ,0<C ∧ ∀ s : ℂ,1/2≤s.re→s.re≤3/2→1≤|s.im|→
      ‖(denominator q ψ s)⁻¹‖≤C*((1+|s.im|)^13*Real.exp (Real.pi*|s.im|)) := by
  obtain ⟨D,hD,hd⟩ := reciprocal_L_bound q ψ
  obtain ⟨G,hG,hg⟩ := GammaInverseVerticalStrip.exists_bound
  refine ⟨Real.pi^2*G*D,by positivity,?_⟩
  intro s hs hsu ht
  have he : (s.re:ℂ)+Complex.I*s.im=s := by apply Complex.ext <;> simp
  have hGamma := hg s.re s.im hs (by linarith)
  rw [he] at hGamma
  have hpi : ‖((Real.pi:ℂ)^(-s))⁻¹‖≤Real.pi^2 := by
    rw [←Complex.cpow_neg,neg_neg,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact_mod_cast Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi] : 1≤Real.pi)
      (by linarith : s.re≤(2:ℝ))
  have hq : ‖((q:ℂ)^s)⁻¹‖≤1 := by
    rw [←Complex.cpow_neg]
    change ‖((q:ℝ):ℂ)^(-s)‖≤1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (NeZero.pos q))]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
      (by simp;linarith)
  unfold denominator
  rw [mul_inv_rev,mul_inv_rev,mul_inv_rev,norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ 1*((D*(1+|s.im|)^13)*((G*Real.exp (Real.pi*|s.im|))*Real.pi^2)) := by
      exact mul_le_mul hq (mul_le_mul (hd s hs ht)
        (mul_le_mul hGamma hpi (by positivity) (by positivity))
        (by positivity) (by positivity)) (by positivity) zero_le_one
    _ = _ := by ring

/-- A bound for the literal projected primitive-height continuation, uniform on compact spatial sets. -/
lemma continued_bound (A : (Fin 2→Fin q)→ℂ) (ψ : DirichletCharacter ℂ q)
    {K : Set ℍ} (hK : IsCompact K) :
    ∃ C : ℝ,0≤C ∧ ∀ z∈K,∀ s : ℂ,1/2≤s.re→s.re≤3/2→1≤|s.im|→
      ‖continued q A ψ z s‖≤C*((1+|s.im|)^13*Real.exp (Real.pi*|s.im|)) := by
  obtain ⟨C,hC,hc⟩ := BinaryEpsteinVerticalBounds.completed_bound q A hK (1/2) (3/2)
  obtain ⟨D,hD,hd⟩ := denominator_bound q ψ
  refine ⟨C*D,by positivity,?_⟩
  intro z hz s hs hsu ht
  unfold continued
  rw [div_eq_mul_inv,norm_mul]
  exact (mul_le_mul (hc z hz s hs hsu ht) (hd s hs hsu ht) (norm_nonneg _) hC).trans_eq (by ring)

end DirichletWeylBound.BinaryPrimitiveVerticalBounds
