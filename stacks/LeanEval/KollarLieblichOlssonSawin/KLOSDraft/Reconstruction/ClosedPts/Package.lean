module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPts.Abstract
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Basic

set_option maxSynthPendingDepth 3

/-!
# The `closedPts` field of `KLOS.Package` from Bertini and Stacks 0FD5 data (KLOS N4.2.4)

`KLOS.ClosedPtData κ D z m good` packages what the geometry supplies for a closed point `z` and a
degree `m`, relative to a predicate `good` on `L(mD)` (geometrically reduced members):

* `V ⊆ L(mD)` : the sections vanishing at `z` (finite-dimensional); their supports (for nonzero
  members) are closed and contain `z`;
* `sep` : `V` has base locus `{z}` — for `x ≠ z` the members of `V` through `x` lie in a subspace not
  containing `V` (Stacks 0FD5: for `m ≫ 0` sections vanishing at `z` generate `𝒪(m)` on `X ∖ {z}`);
* `open_` : the good members contain a nonempty Zariski-open subset of `V` (Bertini, KLOS EF-13
  applied to the immersion `X ∖ {z} → ℙ(V)`).

`KLOS.closedPts_of_data` then yields the `closedPts` field of `Package`, given that good members
lie in the sweep of `W m`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  (κ : Type u) [Field κ] [Algebra κ X.functionField]

/-- The geometric input for the closed point `z` in degree `m`. -/
def ClosedPtData (D : Div X) (z : X) (m : ℕ) (good : L κ (m • D) → Prop) : Prop :=
  ∃ V : Submodule κ (L κ (m • D)), FiniteDimensional κ V ∧
    (∀ f ∈ V, f ≠ 0 → IsClosed (divisorOf (f : X.functionField) + m • D).supp) ∧
    (∀ f ∈ V, f ≠ 0 → z ∈ (divisorOf (f : X.functionField) + m • D).supp) ∧
    (∀ x : X, x ≠ z → ∃ T : Submodule κ (L κ (m • D)), ¬ V ≤ T ∧
      ∀ f ∈ V, f ≠ 0 → x ∈ (divisorOf (f : X.functionField) + m • D).supp → f ∈ T) ∧
    (∃ O : Set V, IsZariskiOpen (k := κ) O ∧ O.Nonempty ∧ ∀ f ∈ O, good (f : L κ (m • D))) ∧
    (∀ f : L κ (m • D), good f → f ≠ 0)

/-- N4.2.4 for one degree: a closed point is the intersection of the supports of finitely many good
members. -/
theorem exists_finset_good_inter_eq [Infinite κ] [NoetherianSpace X] {D : Div X} {z : X} {m : ℕ}
    {good : L κ (m • D) → Prop} (h : ClosedPtData κ D z m good) :
    ∃ s : Finset (L κ (m • D)), (∀ f ∈ s, good f) ∧
      (⋂ f ∈ s, (divisorOf (f : X.functionField) + m • D).supp) = {z} := by
  classical
  obtain ⟨V, hfd, hcl, hz, hsep, ⟨O, hO, hOne, hOgood⟩, hgood0⟩ := h
  obtain ⟨s, hsgood, hs⟩ := exists_finset_inter_eq_singleton (κ := κ) (V := V)
    (fun f => (divisorOf ((f : L κ (m • D)) : X.functionField) + m • D).supp) z
    (fun f => good (f : L κ (m • D)))
    (fun f hf => hcl f f.2 (fun h => hf (Subtype.ext h)))
    (fun f hf => hz f f.2 (fun h => hf (Subtype.ext h)))
    (fun x hx => by
      obtain ⟨T, hT, hTx⟩ := hsep x hx
      refine ⟨T.comap V.subtype, fun htop => hT ?_, fun f hf hxf => hTx f f.2
        (fun h => hf (Subtype.ext h)) hxf⟩
      intro f hf
      have : (⟨f, hf⟩ : V) ∈ T.comap V.subtype := by rw [htop]; trivial
      exact this)
    (fun f hf => fun h => hgood0 f hf (by simpa using congrArg Subtype.val h))
    ⟨O, hO, hOne, hOgood⟩
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    exact hsgood g hg
  · rw [← hs]
    ext y
    simp only [Set.mem_iInter, Finset.mem_image]
    constructor
    · exact fun h g hg => h g.1 ⟨g, hg, rfl⟩
    · rintro h f ⟨g, hg, rfl⟩
      exact h g hg

/-- The `closedPts` field of `Package` (N4.2.4): from the Bertini/0FD5 data in all large degrees,
and good members lying in the sweep. -/
theorem closedPts_of_data [Infinite κ] [NoetherianSpace X] {D : Div X}
    (W : (m : ℕ) → Set (Submodule κ (L κ (m • D))))
    (good : (m : ℕ) → L κ (m • D) → Prop) (hgood : ∀ m, ∀ f, good m f → InSweep κ (W m) f)
    (hdata : ∀ z : X, IsClosed ({z} : Set X) → ∃ m₀, ∀ m ≥ m₀, ClosedPtData κ D z m (good m)) :
    ∀ z : X, IsClosed ({z} : Set X) → ∃ m₀, ∀ m ≥ m₀, ∃ s : Finset (L κ (m • D)),
      (∀ f ∈ s, InSweep κ (W m) f) ∧
        (⋂ f ∈ s, (divisorOf (f : X.functionField) + m • D).supp) = {z} := by
  intro z hz
  obtain ⟨m₀, hm₀⟩ := hdata z hz
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨s, hs, hsz⟩ := exists_finset_good_inter_eq κ (hm₀ m hm)
  exact ⟨s, fun f hf => hgood m f (hs f hf), hsz⟩

end KLOS

end
