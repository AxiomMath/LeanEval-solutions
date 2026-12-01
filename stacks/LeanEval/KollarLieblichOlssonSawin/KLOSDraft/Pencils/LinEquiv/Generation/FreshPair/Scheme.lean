module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.GeomIrr
public import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# Scheme-level Bertini input for 6.5.9* (`Generation/FreshPair/`)

The remaining geometric input of the residual case (the case `|nA|` is proved in `MemberScheme.lean`
from the Bertini cluster API; the rest of the residual case is in `ResidualOff.lean`).

* `bertini_geomIrred_offBase`: geometric irreducibility of `Z(s) ∖ P` for general `s ∈ H⁰(I_P ⊗ L^n)`
  (the geometric form of `bertini_16_irreducible` with `W = I(P)`, `Z = X`; not in the API yet).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- **Bertini, geometric irreducibility off a prime divisor** (book 10.1.16(1) in its geometric form,
with `W = I(P)` the ideal of a prime divisor and `Z = X`; compare `Tuple.bertini_step_uniform` for `W` a
finite set of closed points).  `X` normal projective of dimension `≥ 2` over `k` (char `0`, `k`
algebraically closed in `K(X)`), `L` ample, `P` a prime divisor.  For `n ≫ 0` and a general section
`s ∈ V_n(P) = H⁰(I_P ⊗ L^n)`, the open subscheme `Z(s) ∖ P` of the zero scheme is geometrically
irreducible over `k`.  (Proof: apply 10.1.14 over `k̄` to the linear system `V_n(P)`, which is
base point free off `P` and defines an immersion `X ∖ P → ℙ(V_n(P)^∨)` for `n ≫ 0` (Stacks 0FD5), and
descend with the norm trick of 10.1.15.) -/
theorem bertini_geomIrred_offBase [IsProper f] (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) {L : X.Modules}
    [Stacks.Ample.IsInvertibleModule X L] (hL : Scheme.Modules.IsAmple X L) (P : CodimOne X) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n →
      ∀ [FiniteDimensional k (Stacks.SectionsVanishingOnSubscheme.vanishingSections k f
        (Stacks.Chow.integralComponentAt P.1) L n)],
      Bertini.IsGeneral (k := k)
        (V := Stacks.SectionsVanishingOnSubscheme.vanishingSections k f
          (Stacks.Chow.integralComponentAt P.1) L n)
        (fun s => GeometricallyIrreducible (Bertini.offBaseHom f
          (Stacks.Chow.zeroSchemeOfSection X (Stacks.Ample.tensorPowModule X L n) (Bertini.sec s))
          (Stacks.Chow.integralComponentAt P.1))) := by
  classical
  haveI := hX.irreducible
  haveI := hX.isIntegral
  haveI := hX.charZero
  haveI : GeometricallyIrreducible f := Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar hX
  set W : X.IdealSheafData := Stacks.Chow.integralComponentAt P.1 with hW
  -- `X ∖ W` is nonempty
  haveI : Nonempty (Bertini.S16.openOff W) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hgen : genericPoint X ∈ (W.support : Set X) := by
      by_contra hg
      exact (hne.false ⟨genericPoint X, hg⟩ : False)
    rw [hW, Stacks.Chow.coe_support_integralComponentAt] at hgen
    have h1 : P.1 ⤳ genericPoint X := specializes_iff_mem_closure.2 hgen
    have h2 : P.1 = genericPoint X := (h1.antisymm (genericPoint_specializes _)).eq
    have h3 : Order.coheight P.1 = 1 := P.2
    rw [h2] at h3
    letI := specializationOrder X
    have : Order.coheight (genericPoint X) = 0 := by
      show Order.coheight (⊤ : X) = 0
      exact Order.coheight_top X
    rw [this] at h3
    exact absurd h3 (by norm_num)
  have hdimA : (2 : WithBot ℕ∞) ≤ topologicalKrullDim
      ((⊥ : X.IdealSheafData).comap (Bertini.S16.openOff W).ι).subscheme := by
    obtain ⟨e, -⟩ := Bertini.S16.exists_iso_comap_open (⊥ : X.IdealSheafData) (Bertini.S16.openOff W)
    haveI : Nonempty ↑((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ (Bertini.S16.openOff W)) := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (Bertini.S16.openOff W))
      obtain ⟨y, hy⟩ := (⊥ : X.IdealSheafData).subschemeι.surjective x.1
      exact ⟨⟨y, by simpa [hy] using x.2⟩⟩
    haveI : Nonempty (⊥ : X.IdealSheafData).subscheme :=
      ⟨((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ (Bertini.S16.openOff W)).ι (Classical.arbitrary _)⟩
    haveI : IrreducibleSpace (⊥ : X.IdealSheafData).subscheme :=
      (asIso (⊥ : X.IdealSheafData).subschemeι).schemeIsoToHomeo.isOpenEmbedding.irreducibleSpace
    haveI : LocallyOfFiniteType ((⊥ : X.IdealSheafData).subschemeι ≫ f) := inferInstance
    have h1 := Stacks.Duality.Lichtenbaum.topologicalKrullDim_eq_of_isOpenImmersion k
      ((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ (Bertini.S16.openOff W)).ι
      ((⊥ : X.IdealSheafData).subschemeι ≫ f)
    rw [topologicalKrullDim_homeomorph e.schemeIsoToHomeo, ← h1,
      topologicalKrullDim_homeomorph (asIso (⊥ : X.IdealSheafData).subschemeι).schemeIsoToHomeo, hdX]
    exact_mod_cast (by omega : 2 ≤ d + 1)
  obtain ⟨n₀, hn₀⟩ := Stacks.SectionsVanishingOnSubscheme.exists_bound_generatesOffSupport_and_isImmersion k f W
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
  refine ⟨n₀, fun n hn _ => ?_⟩
  obtain ⟨h, himm⟩ := hn₀ n hn
  have key := KLOS.FreshPair.geomIrred_general_at f W hdimA n h (fun N b => (himm N b).1)
  have hfun : (fun s : ↥(Stacks.SectionsVanishingOnSubscheme.vanishingSections k f W L n) =>
      GeometricallyIrreducible (Bertini.offBaseHom f ((⊥ : X.IdealSheafData) ⊔
        Stacks.Chow.zeroSchemeOfSection X (Stacks.Ample.tensorPowModule X L n) (Bertini.sec s)) W)) =
      (fun s => GeometricallyIrreducible (Bertini.offBaseHom f
        (Stacks.Chow.zeroSchemeOfSection X (Stacks.Ample.tensorPowModule X L n) (Bertini.sec s)) W)) := by
    funext s
    rw [bot_sup_eq]
  rw [hfun] at key
  exact key

end KLOS.FreshPair

end
