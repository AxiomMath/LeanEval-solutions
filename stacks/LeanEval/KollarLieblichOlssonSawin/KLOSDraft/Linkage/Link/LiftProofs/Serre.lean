module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.LinkInputs

set_option maxSynthPendingDepth 3

/-!
# Serre-type inputs for the lifting nodes `exists_goodLift`, `exists_goodLift_curve` (book 8.6.2)

* `serre_surjective` (H1): for `L` ample on a projective `X`, a closed immersion `ι : T ⟶ X` and `m ≫ 0`,
  `Γ(X, L^m) → Γ(T, L^m|_T)` is surjective (Serre vanishing `H¹(X, I_T ⊗ L^m) = 0` and the long
  exact sequence of `0 → I_T ⊗ L^m → L^m → ι_* ι^* L^m → 0`).
* `serre_generated` : for `m ≫ 0` the sections of `L^m` vanishing on `T` generate `L^m` at every point
  outside `T` (`I_T ⊗ L^m` is globally generated, Stacks 01PS / 0B5T).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

instance isClosedImmersion_redSubι {X : Scheme.{u}} (Z : Set X) : IsClosedImmersion (redSubι Z) := by
  exact IsClosedImmersion.instSubschemeι (redIdeal Z)

/-- **H1, Serre surjectivity** (EXTERNAL; Stacks 01XT/0B5U + Serre vanishing
`Stacks.exists_isZero_hgroup_tensorPowTwist` applied to `I_T`, then the long exact sequence). -/
theorem serre_surjective (h : NPVar X k f) (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsAmple X L) {T : Scheme.{u}} (ι : T ⟶ X) [IsClosedImmersion ι] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Function.Surjective (pullbackGlobalSections ι (tensorPowModule X L m)) :=
  haveI := h.isProper
  Serre.serre_surjective' f L hL ι

/-- **H1', global generation of `I_T ⊗ L^m`** (EXTERNAL; Stacks 01PS ample ⇒ `F ⊗ L^m` globally
generated for the coherent ideal sheaf `F = I_T`): for `m ≫ 0` and every `x ∉ ι(T)` there is a
section of `L^m` vanishing on `T` and not vanishing at `x`. -/
theorem serre_generated (h : NPVar X k f) (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsAmple X L) {T : Scheme.{u}} (ι : T ⟶ X) [IsClosedImmersion ι] :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ x : X, x ∉ Set.range ι → ∃ s : Γ(tensorPowModule X L m, ⊤),
      pullbackGlobalSections ι (tensorPowModule X L m) s = 0 ∧
        x ∈ Stacks.Ample.nonvanishingLocus _ s :=
  haveI := h.isProper
  Serre.serre_generated' f L hL ι

end KLOS.Link.Lift

end
