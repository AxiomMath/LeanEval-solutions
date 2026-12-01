module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHValueArithmetic
open Complex HOctantPoisson

/-- Test-independent normalization of the original complete coefficient and cubic phase. -/
lemma normalized_value {q r : ℕ}[NeZero q][NeZero r](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(m : Frequency)(V : ℂ) :
    AdmissibleShortHArithmetic.multiplier χ b/((q:ℂ)*((q*r:ℕ):ℂ)^2)*
      (AdmissibleShortHArithmetic.coefficient χ b m r*AdmissibleShortHArithmetic.phase (q:=q) (r:=r) b m*V)=
    (AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ b m*V)/((q*r:ℕ):ℂ) := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hc : ((q*r:ℕ):ℂ)≠0 := by exact_mod_cast NeZero.ne (q*r)
  rw [AdmissibleShortHArithmetic.coefficient_phase χ hχ]
  calc
    _ = (AdmissibleShortHArithmetic.multiplier χ b*AdmissibleShortHArithmetic.multiplier χ b)*
      ((AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ b m*V)/((q*r:ℕ):ℂ)) := by field_simp
    _ = _ := by rw [AdmissibleShortHArithmetic.multiplier_sq,one_mul]

/-- Every complex spatial value has the exact original H arithmetic normalization at lattice points. -/
lemma sampled_value {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(e : Signs)(z : GlobalHSeries.Index)(V : ℂ) :
    HSeriesMellin.coefficient χ (AdmissibleShortHProfile.twist q b e) z*
      (AdmissibleShortHProfile.normalization χ b (HSeriesMellin.point z)*
        (JointModulusMellin.cubicPhase q (AdmissibleShortHProfile.phaseSign b e) (HSeriesMellin.point z)*V))=
    letI : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
    (AdmissibleShortDyadicPoisson.dualCoefficient (r:=z.2.2.val) χ b (octant e (HActualMellin.frequency z))*V)/
      ((q*z.2.2.val:ℕ):ℂ) := by
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  rw [←AdmissibleShortHProfile.coefficient_point χ b e z,←AdmissibleShortHProfile.phase_point b e z]
  have h := normalized_value (r:=z.2.2.val) χ hχ b (octant e (HActualMellin.frequency z)) V
  unfold AdmissibleShortHProfile.normalization
  rw [HActualMellin.modulus_point]
  push_cast at h ⊢
  linear_combination h

end DirichletWeylBound.AdmissibleShortHValueArithmetic
