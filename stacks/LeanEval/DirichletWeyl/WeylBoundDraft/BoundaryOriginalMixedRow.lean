module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleNormalForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedAtomScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryOriginalMixedRow
open Complex BoundaryScalarProjection BoundaryPartialFourierDecomposition

/-- A nonzero literal row determines its scalar character uniquely. -/
theorem character_unique {q : ℕ} [NeZero q] (ψ φ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : K≠0)
    (hψ : HasCharacter ψ K) (hφ : HasCharacter φ K) : ψ=φ := by
  by_contra hn
  have hh := project_eigen ψ φ K hφ
  rw [project_fixed ψ K hψ, ite_eq_right (Ne.symm hn)] at hh
  exact hK hh

/-- The actual mixed row is nonzero, including a trivial axis factor. -/
theorem nonzero {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) :
    (fun cd : ZMod (a*b)×ZMod (a*b) => MixedDivisorHecke.row h χ cd.1 cd.2) ≠ 0 := by
  let e := ZMod.chineseRemainder h
  intro hz
  have hh := congrFun hz (e.symm (0,1),e.symm (1,0))
  change axis _ (e (e.symm (0,1))).1 (e (e.symm (1,0))).1 *
    transverse _ (e (e.symm (0,1))).2 (e (e.symm (1,0))).2 = 0 at hh
  simp only [e.apply_symm_apply, BoundaryMixedFourier.transverse_eq hb,
    axis, ite_true, map_one, mul_one] at hh
  exact one_ne_zero hh

/-- Exact original-character compatibility identifies a separated witness with the genuine
mixed row at all residues, including bad-prime modes. -/
theorem eq_mixed {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (K : ZMod (a*b)×ZMod (a*b)→ℂ)
    (hK : ∀ c d : ℤ, K ((c:ZMod (a*b)),(d:ZMod (a*b))) =
      BoundarySeparatedRow.row h κ η (c:ZMod (a*b)) (d:ZMod (a*b)))
    (hc : ∀ z : ℤ, ((χ⁻¹)^2) (z:ZMod (a*b))=κ (z:ZMod a)*η (z:ZMod b)) :
    K=(fun cd => MixedDivisorHecke.row h χ cd.1 cd.2) := by
  obtain ⟨rfl,rfl⟩ := BoundaryCompatibleNormalForm.factors h χ κ η hc
  funext cd
  rcases cd with ⟨c,d⟩
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective d
  rw [hK, BoundarySeparatedRow.mixed h hb]
  rfl

/-- The fixed scalar character of a compatible mixed atom is the ratio of its exact
original inducing pair; the Dirichlet denominator can therefore be identified. -/
theorem scalar_eq {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ ψ : DirichletCharacter ℂ (a*b))
    (hψ : HasCharacter ψ (fun cd => MixedDivisorHecke.row h χ cd.1 cd.2)) :
    ψ=MixedInducingPair.psi h χ :=
  character_unique ψ _ _ (nonzero h hb χ) hψ (MixedAtomScalar.hasCharacter h χ)

end DirichletWeylBound.BoundaryOriginalMixedRow
