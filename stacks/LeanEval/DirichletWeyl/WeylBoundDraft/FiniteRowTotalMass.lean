module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowCharacterProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicRowLFunction

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FiniteRowTotalMass
open Classical

/-- Simultaneous multiplication by a unit permutes every finite bottom row. -/
lemma sum_unit (q : ℕ+) (K : ZMod q→ZMod q→ℂ) (u : (ZMod q)ˣ) :
    (∑ c,∑ d,K ((u:ZMod q)*c) ((u:ZMod q)*d))=∑ c,∑ d,K c d := by
  have h (c : ZMod q) := Equiv.sum_comp u.mulLeft (K c)
  simp only [Units.mulLeft_apply] at h
  simp_rw [h]
  exact Equiv.sum_comp u.mulLeft (fun c=>∑ d,K c d)

/-- Total projected mass vanishes whenever the literal total finite row mass does. -/
lemma projected_total_zero (q : ℕ+) (K : ZMod q→ZMod q→ℂ)
    (hK : (∑ c,∑ d,K c d)=0) (ψ : DirichletCharacter ℂ q) :
    (∑ c,PeriodicRowLFunction.mass q (FiniteRowCharacterProjection.project q K ψ) c)=0 := by
  simp only [PeriodicRowLFunction.mass,FiniteRowCharacterProjection.project,←Finset.mul_sum]
  have hs (c : ZMod q) :
      (∑ d,∑ u : (ZMod q)ˣ,ψ (u:ZMod q)*K ((u⁻¹:(ZMod q)ˣ)*c) ((u⁻¹:(ZMod q)ˣ)*d))=
        ∑ u : (ZMod q)ˣ,∑ d,ψ (u:ZMod q)*K ((u⁻¹:(ZMod q)ˣ)*c) ((u⁻¹:(ZMod q)ˣ)*d) := Finset.sum_comm
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro u _
  simp only [←Finset.mul_sum]
  rw [sum_unit,hK,mul_zero]

end DirichletWeylBound.FiniteRowTotalMass
