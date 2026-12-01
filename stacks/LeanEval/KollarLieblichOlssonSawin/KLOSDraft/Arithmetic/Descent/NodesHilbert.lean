module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Asm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertFinEtaleSet
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Main

set_option maxSynthPendingDepth 3

/-!
# Descent cluster: D4 (Hilbert set for the Néron-good locus)

Split off from `Nodes.lean` to avoid an import cycle (needs `lang_neron_sections`, which uses
`MordellWeil.Main`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]
variable {f : k[X]} {J : Over (Spec (CommRingCat.of (Localization.Away f)))} [GrpObj J]

/-- **D4.** `k₁` finitely generated over `ℚ`; `J` an abelian scheme over `A = k[X]_f` and
`J_{k₁}` its base change over `k₁[X]_f`. There is a Hilbert set `H₁ ⊆ k₁` such that for
`a ∈ H₁` (with `f(a) ≠ 0`) the specialization `𝒥(U_{k₁}) → 𝒥_a(k₁)` has torsion kernel on **all**
sections. Proof: Kummer ring of `J_{k₁}` (Lang–Néron over `k₁`) and
`hilbert_finite_etale_set`, as in `neron_specialization_hilbert_set`. -/
theorem neronGood_hilbertSet (k₁ : Type u) [Field k₁] [CharZero k₁] [Algebra k k₁]
    (hk₁ : Algebra.EssFiniteType ℚ k₁) (hf : f ≠ 0) [IsCommMonObj J] [IsAbelianScheme J] :
    ∃ H₁ : Set k₁, IsHilbertSet H₁ ∧ ∀ a ∈ H₁, ∀ h : IsUnit (Polynomial.aeval a f),
      ∀ s : Sec f J k₁, Sp f J k₁ a h s = 1 → IsOfFinOrder s := by
  obtain ⟨J', _, _, e, hcompat⟩ := baseChange_abelian k₁ f J
  have hf₁ : f.map (algebraMap k k₁) ≠ 0 := by
    intro h0
    exact hf ((Polynomial.map_eq_zero_iff (algebraMap k k₁).injective).mp h0)
  have hJ := lang_neron_sections hk₁ _ hf₁ J'
  obtain ⟨KR⟩ := exists_kummerRing _ hf₁ J' hJ
  refine ⟨_, hilbert_finite_etale_set _ hf₁ KR.B, ?_⟩
  rintro a ⟨h', hfield⟩ h s hs
  have hv : VanishesAt J' (evalAway (f.map (algebraMap k k₁)) a h').toRingHom (e.symm s) :=
    (hcompat a h h' _).mpr (by simpa using hs)
  have := KR.isOfFinOrder_of_vanishes J' (by norm_num) hJ _
    (evalAway_surjective _ a h') hfield _ hv
  simpa using MonoidHom.isOfFinOrder e.toMonoidHom this


end KLOS.Descent

end
