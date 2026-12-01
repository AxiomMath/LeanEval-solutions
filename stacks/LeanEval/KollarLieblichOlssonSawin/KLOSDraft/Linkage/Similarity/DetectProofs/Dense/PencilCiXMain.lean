module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCiXLeaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCiXCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCiXGeom

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Assembling a `GoodCI` witness from the output of `ci_generic_good` and the general leaves

`goodCI_of_data`: for an `s'` with the properties given by `Lsim.ci_generic_good`
(irreducible, `dim = n - c`, `LefGoodSet`, `D_x`-curves) and the general-position properties of
`PencilCiXLeaves.lean` (CM along `S`, `ι.ker = ciIdeal`, geometric irreducibility), `s'` has a good
model: all fields of `CIWit` are proved here (`NPVar` via `Proved`-style arguments:
`normal` from `LefschetzGoodAux`, `proj` from the closed immersion, `algClosed` from geometric
irreducibility in characteristic zero; `w` from the dimension formula).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem goodCI_of_data (hX : NPVar X k f) (n : ℕ) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X)) (m' : Fin c → ℕ)
    (s' : ∀ j, Γ(tpow X A (m' j), ⊤))
    (hT0 : IsIrreducible (ciSet (fun i : Fin c => tpow X A (m' i)) s') ∧
        topologicalKrullDim (ciSet (fun i : Fin c => tpow X A (m' i)) s') = ((n - c : ℕ) : ℕ∞) ∧
        LefGoodSet (ciSet (fun i : Fin c => tpow X A (m' i)) s') ∧
        ∀ x ∈ xs, (closure {x.1} ∩ ciSet (fun i : Fin c => tpow X A (m' i)) s').Nonempty ∧
          IsIrreducible (closure {x.1} ∩ ciSet (fun i : Fin c => tpow X A (m' i)) s') ∧
          topologicalKrullDim ↥(closure {x.1} ∩ ciSet (fun i : Fin c => tpow X A (m' i)) s') + 1 =
            topologicalKrullDim ↥(ciSet (fun i : Fin c => tpow X A (m' i)) s'))
    (hcm : ∀ z ∈ ciSet (fun j : Fin c => tpow X A (m' j)) s',
          IsCohenMacaulayLocalRing (X.presheaf.stalk z))
    (hker : ∀ (Zs : Scheme.{u}) (_ : IsIntegral Zs) (_ : IsLocallyNoetherian Zs)
          (ι : Zs ⟶ X) (_ : IsClosedImmersion ι),
          Set.range ι = ciSet (fun j : Fin c => tpow X A (m' j)) s' →
          ι.ker = ciIdeal A m' s')
    (hgi : ∀ (Zs : Scheme.{u}) (_ : IsIntegral Zs) (_ : IsLocallyNoetherian Zs)
          (ι : Zs ⟶ X) (_ : IsClosedImmersion ι),
          Set.range ι = ciSet (fun j : Fin c => tpow X A (m' j)) s' →
          GeometricallyIrreducible (ι ≫ f)) :
    GoodCI f A xs m' s' := by
  obtain ⟨-, hdim, ⟨Zs, hi, hn', ι, hcl, hrange, hlef⟩, hcurve⟩ := hT0
  haveI := hi
  haveI := hn'
  haveI := hcl
  refine ⟨Zs, hi, hn', ι, hcl, ?_⟩
  haveI := hX.charZero
  have hdimZ : topologicalKrullDim Zs = 2 := by
    rw [← CiX.topologicalKrullDim_range ι, hrange, hdim]
    have : n - c = 2 := by omega
    rw [this]; rfl
  have hproj : KLOS.LeanEvalDefs.IsProjectiveHom (ι ≫ f) := by
    obtain ⟨m, i, hi, hf⟩ := hX.proj
    exact ⟨m, ι ≫ i, inferInstance, by rw [hf, Category.assoc]⟩
  haveI : LocallyOfFiniteType (ι ≫ f) := locallyOfFiniteType_of_isProjectiveHom hproj
  haveI : GeometricallyIrreducible (ι ≫ f) := hgi Zs hi hn' ι hcl hrange
  have hnp : NPVar Zs k (ι ≫ f) :=
    ⟨hX.charZero, inferInstance, hlef.1, hproj, CiX.algClosed_of_geometricallyIrreducible _⟩
  refine ⟨⟨hlef, hnp, hdimZ, ?_⟩, hrange, hker Zs hi hn' ι hcl hrange, ?_⟩
  · intro x hx
    obtain ⟨-, hirr, hd⟩ := hcurve x hx
    rw [← hrange] at hirr hd
    exact CiX.exists_codimOne_curve (ι ≫ f) ι hdimZ x.1 hirr hd
  · intro z
    exact hcm (ι z) (hrange ▸ ⟨z, rfl⟩)

end KLOS.Lsim.Dense

end
