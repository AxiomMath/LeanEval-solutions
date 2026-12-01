module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowUniformKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.PNatReciprocalTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowUniformTail
open Real OriginalKLLowTest PositivePowerLattice

/-- A uniform, genuine tail for the original low-test positive-modulus series, with its level
factor retained. The cutoff is on the existing positive multiplier r in c=q*r. -/
theorem bound : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 1≤T →
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ), 0<n → 0<m →
    ∀ R : ℝ, 0<R →
      let f := OriginalGramModulusLimit.term χ n m (seed T) (seed T)
      Summable (fun r:ℕ+ => ‖PNatReciprocalTail.tail R f r‖) ∧
      (∑'r:ℕ+,‖PNatReciprocalTail.tail R f r‖)≤
        C*T^10*((n:ℝ)*m)/(q:ℝ)^2*R^(-(1/2:ℝ)) ∧
      ‖(∑'r:ℕ+,f r)-(∑'r:ℕ+,if (r:ℝ)≤R then f r else 0)‖≤
        C*T^10*((n:ℝ)*m)/(q:ℝ)^2*R^(-(1/2:ℝ)) := by
  obtain ⟨K,hK,hb⟩ := OriginalLowUniformKernel.norm_term
  let S : ℝ := ∑'r:ℕ+,coordinate (3/2) r
  have hS : 0≤S := tsum_nonneg (fun r => (coordinate_pos _ _).le)
  refine ⟨K*(S+1),by positivity,?_⟩
  intro T hT q hq χ n m hn hm R hR
  dsimp only
  let f := OriginalGramModulusLimit.term χ n m (seed T) (seed T)
  let H : ℝ := K*T^10*((n:ℝ)*m)/(q:ℝ)^2
  have hH : 0≤H := by dsimp [H]; positivity
  have hf (r:ℕ+) : ‖f r‖≤H/(r:ℝ)^2 := by
    simpa only [H,f,Nat.cast_mul,mul_pow,div_div] using hb T hT χ n m hn hm r
  have ht := PNatReciprocalTail.bound hH hR f hf
  have he : H*R^(-(1/2:ℝ))*S≤
      K*(S+1)*T^10*((n:ℝ)*m)/(q:ℝ)^2*R^(-(1/2:ℝ)) := by
    calc
      _ ≤ H*R^(-(1/2:ℝ))*(S+1) := by gcongr; linarith
      _ = _ := by dsimp [H]; ring
  exact ⟨ht.1,ht.2.trans he,(PNatReciprocalTail.difference hH hR f hf).trans he⟩

end DirichletWeylBound.OriginalLowUniformTail
