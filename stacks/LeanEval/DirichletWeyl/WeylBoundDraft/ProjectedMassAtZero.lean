module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowCharacterProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicRowLFunction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ProjectedMassAtZero
open Complex FiniteRowCharacterProjection PeriodicRowLFunction

lemma mass_unit (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (ψ : DirichletCharacter ℂ q)
    (a : (ZMod q)ˣ) (c : ZMod q) :
    mass q (project q K ψ) ((a:ZMod q)*c)=ψ (a:ZMod q)*mass q (project q K ψ) c := by
  unfold mass
  rw [←Equiv.sum_comp (Units.mulLeft a)]
  change (∑ d : ZMod q,project q K ψ ((a:ZMod q)*c) ((a:ZMod q)*d))=_
  simp only [project_unit,Finset.mul_sum]

lemma exists_unit_ne_one (q : ℕ+) (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) :
    ∃ a : (ZMod q)ˣ, ψ (a:ZMod q) ≠ 1 := by
  classical
  by_contra hn
  push Not at hn
  apply hψ
  apply MulChar.ext
  intro a
  simpa only [MulChar.one_apply_coe] using hn a

/-- Every nonprincipal scaling component has zero mass at the zero first coordinate. -/
lemma mass_zero (q : ℕ+) (K : ZMod q → ZMod q → ℂ) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ≠ 1) : mass q (project q K ψ) 0=0 := by
  obtain ⟨a,ha⟩ := exists_unit_ne_one q ψ hψ
  by_contra hz
  have h := mass_unit q K ψ a 0
  simp only [mul_zero] at h
  exact ha (mul_right_cancel₀ hz (h.symm.trans (one_mul _).symm))

end DirichletWeylBound.ProjectedMassAtZero
