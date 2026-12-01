module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.SetupBC

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Zero sets of `K`-combinations of pulled-back sections

Dictionary between the Linkage cluster's base change of sections (`bcMod`, `bcSec`, `bcComb`:
pull-back along `bcP : Z_K ⟶ Z` of `L₀^d`) and the Ji cluster's (`Ji.bcPow`, `Ji.bcPhi`,
`Ji.bcSys`: pull-back followed by `pullback (L₀^d) ≅ (pullback L₀)^d`, `Ji.bcPowIso`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Lsim.Dense

variable {Z : Scheme.{u}} {k : Type u} [Field k] (g : Z ⟶ Spec (.of k)) (K : Type u) [Field K]
  [Algebra k K] {L₀ : Z.Modules} [IsInvertibleModule Z L₀] {d : ℕ}
  (V : KLOS.Bertini.LinSys g (tensorPowModule Z L₀ (d : ℤ)))

/-- **Zero set of a `K`-combination.**  For `b : J → V` and `c : J → K`, the zero set on `Z_K` of
`Σ cᵢ · bcSec (bᵢ)` (a section of `bcP^*(L₀^d)`) is the Ji locus of `Σ cᵢ • bcPhi (bᵢ)` (a
section of `(bcP^* L₀)^d`).

Proof: `bcPhi (bᵢ) = (bcPowIso d).hom.app ⊤ (bcSec (bᵢ))` by definition of `bcPow`
(`Ji.bcPow = homSecₗ (bcPowIso d).hom ∘ bcSecSL`), the map `(bcPowIso d).hom.app ⊤` is `K`-linear
(`homSecₗ`), so `sec (Σ cᵢ • bcPhi bᵢ) = (bcPowIso d).hom.app ⊤ (bcComb b c)`; zero sets are
invariant under module isomorphisms (`Ji.CIA.zeroSetOf_congr_iso`; `locus = zeroLocus = zeroSetOf`,
cf. `zeroScheme_support_eq`; the `hiso` step in the proof of `Ji.locus_bcPhi`).  The `K`-module structure
on `Γ(bcMod, ⊤)` in `bcComb` is via `algebraMapΓ (bcQ g K)`, and `bcQ g K` is
`Lefschetz.bcStruct g K` (both are `pullback.snd`). -/
theorem zeroSetOf_bcComb_eq_locus {J : Type} [Fintype J] (b : J → V) (c : J → K) :
    zeroSetOf (bcMod g K (tensorPowModule Z L₀ (d : ℤ))) (bcComb g K _ (fun i => KLOS.Bertini.sec (b i)) c) =
      KLOS.Bertini.locus (∑ i, c i • KLOS.Ji.bcPhi g K V (b i)) := by
  set e := KLOS.Ji.bcPowIso g K (L₀ := L₀) d
  have hsec : KLOS.Bertini.sec (∑ i, c i • KLOS.Ji.bcPhi g K V (b i)) =
      Scheme.Modules.Hom.app e.hom ⊤ (bcComb g K _ (fun i => KLOS.Bertini.sec (b i)) c) := by
    have hs : KLOS.Bertini.sec (∑ i, c i • KLOS.Ji.bcPhi g K V (b i)) =
        ∑ i, c i • KLOS.Ji.bcPow g K (L₀ := L₀) d (b i : _) := by
      unfold KLOS.Bertini.sec
      rw [Submodule.coe_sum]
      rfl
    rw [hs]
    unfold bcComb
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Scheme.Modules.Hom.app_smul]
    congr 1
    exact congrArg (Scheme.Modules.Hom.app e.hom ⊤)
      (congrArg (fun ψ => ψ (KLOS.Bertini.sec (b i)))
        (AlgebraicGeometry.pullbackGlobalSections_eq_unit (KLOS.Lefschetz.bcProj g K) _))
  have h1 : KLOS.Bertini.locus (∑ i, c i • KLOS.Ji.bcPhi g K V (b i)) =
      zeroSetOf _ (KLOS.Bertini.sec (∑ i, c i • KLOS.Ji.bcPhi g K V (b i))) :=
    by
      ext x
      have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme _
        (KLOS.Bertini.sec (∑ i, c i • KLOS.Ji.bcPhi g K V (b i))) x
      simp only [KLOS.Bertini.locus, KLOS.Bertini.zeroLocus, zeroSetOf, Set.mem_compl_iff, this,
        not_not]
      rfl
  rw [h1, hsec]
  unfold zeroSetOf
  rw [Stacks.Ample.nonvanishingLocus_congr e]

end KLOS.Lsim.Dense

end
