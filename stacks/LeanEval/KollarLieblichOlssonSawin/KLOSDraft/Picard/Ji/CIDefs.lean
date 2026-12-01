module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CI
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIPoly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelCart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese

set_option maxSynthPendingDepth 3

/-!
# Assembly of `Lsim.ci_generic_good` (book 8.5.10, geometric part)

The inductive invariant is a predicate on the *set* `σ = Z_j = ⋂_{i<j} Z(sᵢ) ⊆ X` (the scheme
structure on `Z_j` is existentially hidden in `CICore`), so the induction is a pure fibred-density
statement (`isZDense_chain`) in which the `j`-th section is chosen densely given `Z_j`.

* `isZDense_cons`, `isZDense_chain`: pure algebra (CIAssembly).
* `CISetGood j σ`: set-level clauses (irreducible, dimension, `D_x ∩ σ`, `Sing X ∩ σ` far in `X`);
  they hold for a *generic* next section (`ciSet_step_generic`, from `generic_inter_irreducible`).
* `CICore σ`: `σ` is the image of an `NPVar` closed subscheme with `LefschetzGoodAux`; the next one
  holds for a *dense* set of sections (`ciCore_step`, Ji's Lefschetz theorem on `Z_j`).
* `ciGood_step`: generic ∩ dense is dense.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.CIA

variable {X : Scheme.{u}} {k : Type u} [Field k]


/-! ### Definitions -/

section Defs

variable {f : X ⟶ Spec (.of k)}


/-- `S ⊆ Γ(X, L)` is dense for the Zariski topology of the `k`-vector space `Γ(X, L)`. -/
def IsDenseSec (f : X ⟶ Spec (.of k)) (L : X.Modules) (S : Set Γ(L, ⊤)) : Prop :=
  letI := kModule f L; IsDenseSet (k := k) S

/-- `S ⊆ Γ(X, L)` is generic for the Zariski topology of the `k`-vector space `Γ(X, L)`. -/
def IsGenericSec (f : X ⟶ Spec (.of k)) (L : X.Modules) (S : Set Γ(L, ⊤)) : Prop :=
  letI := kModule f L; IsGenericSet (k := k) S

end Defs

/-! ### The inductive invariant -/

section Invariant

variable (f : X ⟶ Spec (.of k)) (n : ℕ) (xs : Finset (CodimOne X))

/-- **Set-level clauses of the invariant at level `j`** for `σ = Z_j`:
(a) `σ` is irreducible of dimension `n - j`; (b) every `D_x ∩ σ`, `x ∈ xs`, is nonempty, irreducible
of dimension `dim σ - 1`; (c) the points of `σ` where `X` is singular have coheight `≥ j + 2` in
`X` (so that codimension-one points of `Z_j` — coheight `j + 1` — are regular points of `X`). -/
def CISetGood (j : ℕ) (σ : Set X) : Prop :=
  IsClosed σ ∧ IsIrreducible σ ∧ topologicalKrullDim σ = ((n - j : ℕ) : ℕ∞) ∧
  (∀ p ∈ σ, ¬ IsRegPt p → ((j + 2 : ℕ) : ℕ∞) ≤ coheight p) ∧
  ∀ x ∈ xs, (closure {x.1} ∩ σ).Nonempty ∧ IsIrreducible (closure {x.1} ∩ σ) ∧
    topologicalKrullDim ↥(closure {x.1} ∩ σ) + 1 = topologicalKrullDim ↥σ

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **Scheme-level part of the invariant**: `σ` is the image of a closed immersion `ι : Z ⟶ X` of a
normal projective geometrically integral variety `Z` over `k` satisfying `LefschetzGoodAux`. -/
def CICore (σ : Set X) : Prop :=
  ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsLocallyNoetherian Z) (ι : Z ⟶ X)
    (_ : IsClosedImmersion ι), Set.range ι = σ ∧ NPVar Z k (ι ≫ f) ∧ LefschetzGoodAux ι

/-- The full invariant at level `j`. -/
def CIGood (j : ℕ) (σ : Set X) : Prop := CISetGood n xs j σ ∧ CICore f σ

end Invariant

section Reg

variable {f : X ⟶ Spec (.of k)}

theorem coheight_arith (a : WithBot ℕ∞) (c : ℕ∞) (j n : ℕ) (hj : j + 1 ≤ n)
    (h1 : a + ((1 : ℕ∞) : WithBot ℕ∞) = (((n - j : ℕ) : ℕ∞) : WithBot ℕ∞))
    (h2 : a + (c : WithBot ℕ∞) = (((n : ℕ) : ℕ∞) : WithBot ℕ∞)) : c = ((j + 1 : ℕ) : ℕ∞) := by
  induction a with
  | bot => simp at h1
  | coe a =>
    norm_cast at h1 h2
    induction a using ENat.recTopCoe with
    | top => exact absurd h1 (by simp; intro h; rw [← ENat.coe_sub] at h; exact ENat.top_ne_coe _ h)
    | coe a =>
      induction c using ENat.recTopCoe with
      | top => exact absurd h2 (by norm_cast)
      | coe c =>
        norm_cast at h1 h2 ⊢
        omega

/-- **Regularity of `X` at the images of the codimension-one points of `Z_j`.** -/
theorem reg_of_coheight (hX : NPVar X k f) [IsIntegral X] (n : ℕ)
    (hn : topologicalKrullDim X = n) {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    (ι : Z ⟶ X) [IsClosedImmersion ι] (j : ℕ) (hj : j + 1 ≤ n)
    (hdim : topologicalKrullDim Z = ((n - j : ℕ) : ℕ∞))
    (hc : ∀ p ∈ Set.range ι, ¬ IsRegPt p → ((j + 2 : ℕ) : ℕ∞) ≤ coheight p)
    (w : CodimOne Z) : IsRegularLocalRing (X.presheaf.stalk (ι w.1)) := by
  haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : LocallyOfFiniteType (ι ≫ f) := inferInstance
  by_contra hnr
  have h1 := KLOS.Bertini.CM.dim_closure_add_coheight (ι ≫ f) w.1
  rw [w.2, hdim] at h1
  have h2 := KLOS.Bertini.CM.dim_closure_add_coheight f (ι w.1)
  rw [hn, dim_closure_closedEmbedding ι.isClosedEmbedding w.1] at h2
  have := coheight_arith _ _ j n hj h1 h2
  have h3 := hc _ ⟨w.1, rfl⟩ hnr
  rw [this] at h3
  norm_cast at h3
  omega

end Reg

section GG

variable {f : X ⟶ Spec (.of k)}

/-- `A^m` is globally generated: every point is off the zero set of some section. -/
def GG (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m : ℕ) :
    Prop :=
  ∀ x : X, ∃ s : Γ(tpow X A m, ⊤), x ∈ Stacks.Ample.nonvanishingLocus (tpow X A m) s

/-- An ample sheaf has globally generated powers from some point on (Serre). -/
theorem exists_gg [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) : ∃ M₁ : ℕ, ∀ m, M₁ ≤ m → GG A m := by
  haveI := hX.isProper
  obtain ⟨M₀, h⟩ := Serre.exists_nv_of_mem_sectionsVanishingOn f A hA ∅ isClosed_empty
  exact ⟨M₀, fun m hm x => by
    obtain ⟨κ, -, hκ⟩ := h m hm x (by simp)
    exact ⟨κ, hκ⟩⟩

/-- Positive powers of an ample sheaf are ample. -/
theorem isAmple_tpow [IsIntegral X] [IsLocallyNoetherian X] (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) {m : ℕ} (hm : 1 ≤ m) :
    Scheme.Modules.IsAmple X (tpow X A m) := by
  have h1 := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 hA
  have h2 := Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple A m hm h1
  exact Scheme.Modules.isAmple_of_iso (Stacks.PowerFamilyBridge.tensorPowerModuleIso X A (m : ℤ)).symm
    (Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _ h2)

end GG

end KLOS.Ji.CIA

end
