module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Lefschetz
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.CiRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIAssembly

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Proof skeleton for `exists_generic_ci_detects` (book 8.5.9, 8.5.10)

* `Lsim.LefGoodSet Z`: `Z ⊂ X` is (the image of) an integral closed subscheme satisfying the
  conclusion of Lefschetz for class groups (`LefschetzGoodAux`, Picard cluster).
* `Lsim.detectsLinSim_of_lefGoodSet` (**8.5.9**, leaf): such a `Z` detects linear similarity to `D_x`
  as soon as `D_x ∩ Z` is nonempty, irreducible of codimension one in `Z`.
* `Lsim.ci_generic_good` (**leaf, 8.5.10 geometric part**): for `mᵢ ≫ 0` a general complete
  intersection is irreducible of dimension `n - c`, `LefGoodSet`, and meets every `D_x` in a
  nonempty irreducible codimension-one subset.

**Statement note on `detectsLinSim_of_lefGoodSet`.** It carries the extra hypotheses `[IsNormal X]` and
`topologicalKrullDim X ≠ ⊤` (approved by klos-lead/B-lead): without them the statement is not
provable (the restriction `restrictDiv` has a junk value on non-normal `X`, and `ξ ∈ closure {x}` is
consistent with the dimension equation when `dim = ⊤`).

**Statement note (reported to B-lead).** `lefschetz_cl_hypersurface` and `bertini_16_*` produce
generic sets for a *fixed* `(X, V)`. Iterating over `s₁, …, s_c` gives only a *nested* generic
set (`s₂` generic in the system restricted to `Z(s₁)`, depending on `s₁`). Turning this into a
nonzero polynomial in the coordinates of the product `∏ Γ(A^{mᵢ})` (as `IsGeneric` demands, and
as the book's "dense open `U ⊂ ∏|mᵢ A|`" says) needs a constructibility/openness-in-families input
that is *not* among the black boxes; it is part of the leaf `ci_generic_good`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

section

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- `Z ⊂ X` is the image of an integral closed subscheme `ι : Zs ⟶ X` satisfying the conclusion
of the Lefschetz theorem for class groups (`LefschetzGoodAux`). -/
def LefGoodSet (Z : Set X) : Prop :=
  ∃ (Zs : Scheme.{u}) (_ : IsIntegral Zs) (_ : IsLocallyNoetherian Zs) (ι : Zs ⟶ X)
    (_ : IsClosedImmersion ι), Set.range ι = Z ∧ LefschetzGoodAux ι

/-- **Book 8.5.9** (leaf). `Z` Lefschetz-good and `D_x ∩ Z` a nonempty irreducible subset of
codimension one in `Z` ⇒ `Z` detects linear similarity to `D_x`.
Proof: `D'|_Z = a[B]`, `D_x|_Z = b[B]` with `a, b > 0` for the unique prime divisor `B` of `Z`
in `D_x ∩ Z`; `a D_x - b D'` restricts to `0` on `Z`, hence is torsion in `Cl(X)` by
`LefschetzGoodAux`. -/
theorem detectsLinSim_of_lefGoodSet [IsNormal X] (hfin : topologicalKrullDim X ≠ ⊤) (Z : Set X)
    (hZ : LefGoodSet Z) (x : CodimOne X)
    (hne : (closure {x.1} ∩ Z).Nonempty) (hirr : IsIrreducible (closure {x.1} ∩ Z))
    (hdim : topologicalKrullDim ↥(closure {x.1} ∩ Z) + 1 = topologicalKrullDim ↥Z) :
    DetectsLinSim Z x := by
  obtain ⟨Zs, hi, hn, ι, hcl, rfl, hlef⟩ := hZ
  haveI := hi
  haveI := hn
  haveI := hcl
  exact CiR.detects_aux ι hfin hlef x hne hirr hdim

end

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **Leaf (8.5.10, geometric part): Lefschetz + Bertini iterated.** -/
theorem ci_generic_good (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : 1 ≤ c) (hcn : c + 2 ≤ n) (xs : Finset (CodimOne X)) :
    ∃ a : ℕ, 0 < a ∧ ∃ M : ℕ, ∀ m : Fin c → ℕ, (∀ i, M ≤ m i ∧ a ∣ m i) →
      IsZDense f (fun i : Fin c => tpow X A (m i))
        {s | IsIrreducible (ciSet (fun i : Fin c => tpow X A (m i)) s) ∧
          topologicalKrullDim (ciSet (fun i : Fin c => tpow X A (m i)) s) = ((n - c : ℕ) : ℕ∞) ∧
          LefGoodSet (ciSet (fun i : Fin c => tpow X A (m i)) s) ∧
          ∀ x ∈ xs, (closure {x.1} ∩ ciSet (fun i : Fin c => tpow X A (m i)) s).Nonempty ∧
            IsIrreducible (closure {x.1} ∩ ciSet (fun i : Fin c => tpow X A (m i)) s) ∧
            topologicalKrullDim ↥(closure {x.1} ∩ ciSet (fun i : Fin c => tpow X A (m i)) s) + 1 =
              topologicalKrullDim ↥(ciSet (fun i : Fin c => tpow X A (m i)) s)} := by
  obtain ⟨a, ha, hAa⟩ := Ji.CIA.exists_pow_veryAmple hX A hA
  obtain ⟨M₁, hM₁⟩ := Ji.CIA.exists_gg hX A hA
  refine ⟨a, ha, max (2 * a) M₁, fun m hm => ?_⟩
  refine (Ji.CIA.ciGood_dense hX n hn A hA a ha hAa c hcn xs m fun i =>
    ⟨(le_max_left _ _).trans (hm i).1, (hm i).2, hM₁ _ ((le_max_right _ _).trans (hm i).1)⟩).mono ?_
  rintro s ⟨⟨-, hirr, hdim, -, hxs⟩, Z, hZi, hZn, ι, hι, hrange, -, hgood⟩
  rw [Set.univ_inter] at hirr hdim hxs hrange
  exact ⟨hirr, hdim, ⟨Z, hZi, hZn, ι, hι, hrange, hgood⟩, hxs⟩

end KLOS.Lsim

end
