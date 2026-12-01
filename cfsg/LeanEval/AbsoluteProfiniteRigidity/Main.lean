module

public import LeanEval.AbsoluteProfiniteRigidity.FG
public import LeanEval.AbsoluteProfiniteRigidity.ResiduallyFinite
public import LeanEval.AbsoluteProfiniteRigidity.Profinite
public import LeanEval.AbsoluteProfiniteRigidity.NikolovSegal
public import LeanEval.AbsoluteProfiniteRigidity.Deep

/-!
# Theorem 7.1, conditional on the classification

Final assembly (BLUEPRINT top-level): `theorem_7_1_of_classification` shows `PSL(2, ℤ[ω])` is
profinitely rigid, combining FG, RF, NS (upgrade `≃*` to `≃ₜ*`, the only use of CFSG), D1 (a
Zariski-dense `ρ : Λ → Γ`), D2 (`ρ` onto) and P3 (`ρ` injective, i.e. Hopfian argument).
Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. of Math. 192 (2020), Theorem 7.1.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

open Group

/-- BMRS Annals 192 (2020), Thm 7.1: assuming the classification of finite simple groups,
`PSL(2, ℤ[ω])` is profinitely rigid. -/
theorem theorem_7_1_of_classification (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ProfinitelyRigid (BianchiGroup 3) := by
  haveI : FG Γ := fg_Γ
  haveI : ResiduallyFinite Γ := residuallyFinite_Γ
  refine ⟨fg_Γ, residuallyFinite_Γ, fun Λ _ _ _ ⟨e⟩ => ?_⟩
  let e' := (toContinuousMulEquiv (nikolovSegalStatement_of_classification hCFSG) Γ Λ e).symm
  obtain ⟨ρ, hρ⟩ := exists_notVirtuallySolvable_hom Λ e'
  have hs := surjective_of_notVirtuallySolvable Λ e' ρ hρ
  exact ⟨(MulEquiv.ofBijective ρ ⟨injective_of_surjective Λ Γ e' ρ hs, hs⟩).symm⟩

end AbsoluteProfiniteRigidity.Submission
