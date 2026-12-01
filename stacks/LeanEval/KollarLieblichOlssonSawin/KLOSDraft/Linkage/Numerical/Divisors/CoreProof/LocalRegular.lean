module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.LReg.Quot

set_option maxSynthPendingDepth 3

/-!
# Regular sequence generating the ideal of `T = Z(t) ∩ V` at each point (book 8.9.6)

From `exists_regular_sequence_at`: `(τ ++ [g])` regular in `𝒪_{X,x}` gives that the images of `τ` form a regular sequence on `𝒪_{X,x}/(g) = 𝒪_{V,z}`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.CoreProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

variable (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
  (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
  (t : ∀ j, Γ(M j, ⊤)) (a : X) (ha : height a = 1)
  (hset : ⋂ j, zeroSupp (M j) (t j) = closure {a})
  (hreg : ∀ x ∈ closure {a}, IsRegPt x) (h : X) (hh : coheight h = 1)
  (hpr : ¬ closure {a} ⊆ closure {h})

include hX hdX ha hset hreg hh hpr in
theorem commonZero_comap_regular (z : (Stacks.Chow.integralComponentAt h).subscheme)
    (hz : z ∈ ((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).support) :
    ∃ rs : List ((Stacks.Chow.integralComponentAt h).subscheme.presheaf.stalk z), rs.length = d ∧
      RingTheory.Sequence.IsRegular
        ((Stacks.Chow.integralComponentAt h).subscheme.presheaf.stalk z) rs ∧
      Ideal.ofList rs = IdealSheafData.stalk
        ((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι) z := by
  have hx_supp : (Stacks.Chow.integralComponentAt h).subschemeι z ∈
      ((commonZero M t).support : Set X) := by
    rw [Scheme.IdealSheafData.support_comap] at hz
    exact hz
  have hxa : (Stacks.Chow.integralComponentAt h).subschemeι z ∈ closure {a} := by
    rw [← hset]
    refine Set.mem_iInter.2 fun j => ?_
    have hle : Stacks.Chow.zeroSchemeOfSection X (M j) (t j) ≤ commonZero M t :=
      le_iSup (fun j => Stacks.Chow.zeroSchemeOfSection X (M j) (t j)) j
    exact Scheme.IdealSheafData.support_antitone hle hx_supp
  have hxh : (Stacks.Chow.integralComponentAt h).subschemeι z ∈ closure {h} := by
    rw [← Stacks.Chow.coe_support_integralComponentAt,
      ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  obtain ⟨g, τ, hlen, hg, hτ, hreg'⟩ :=
    exists_regular_sequence_at hX d hdX M t a ha hset hreg h hh hpr _ hxa hxh
  haveI : IsRegularLocalRing (X.presheaf.stalk ((Stacks.Chow.integralComponentAt h).subschemeι z)) :=
    hreg _ hxa
  have hker : RingHom.ker ((Stacks.Chow.integralComponentAt h).subschemeι.stalkMap z).hom =
      Ideal.span {g} :=
    (AlgebraicGeometry.IdealSheafData.ker_stalkMap_subschemeι _ z).trans hg
  have hsurj : Function.Surjective
      ((Stacks.Chow.integralComponentAt h).subschemeι.stalkMap z).hom :=
    (Stacks.Chow.integralComponentAt h).subschemeι.stalkMap_surjective z
  refine ⟨τ.map ((Stacks.Chow.integralComponentAt h).subschemeι.stalkMap z).hom, by simp [hlen],
    isRegular_map_of_isRegular_append τ g hreg' _ hsurj hker, ?_⟩
  rw [← Ideal.map_ofList, ← hτ]
  exact (AlgebraicGeometry.IdealSheafData.stalk_comap _ _ z).symm

end KLOS.CoreProof

end
