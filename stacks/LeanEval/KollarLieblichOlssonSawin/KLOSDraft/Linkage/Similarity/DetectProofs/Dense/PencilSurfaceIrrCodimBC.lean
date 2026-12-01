module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrCodimBCLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.CodimGE2OfClosureDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.ReducibleClosureDim

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Codimension `≥ 2` of the geometrically reducible locus on a normal projective surface

For `Z` a normal projective surface over `k` (`NPVar`, dimension `2`), `L₀` very ample and `d ≥ 3`,
the geometrically reducible locus `bcRed ⊆ k̄^r` of `Γ(Z, L₀^d)` (in the coordinates of any `k`-basis)
satisfies `CodimGE2`.  This is Ji's Lemma 2.13 / Cor 2.15 (dimension form,
`Ji.closureDim_reducible_add_two_le`) over `k̄`, applied to the base change `Z_{k̄}` with the
linear system `V_{k̄} = span (bcPhi V)` of `V = Γ(Z, L₀^d)` (`Ji.exists_setup213_bc_aux`'s data
`Ji.bcSys`, `Ji.bcPhi`, `Ji.Setup213.baseChange`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Lsim.Dense

variable {Z : Scheme.{u}} {k : Type u} [Field k] {g : Z ⟶ Spec (.of k)}

/-- **Codimension `≥ 2` of the reducible locus on a surface** (Ji Lemma 2.13 over `k̄`).

Route.  Let `K = AlgebraicClosure k`, `V = (⊤ : LinSys g (L₀^d))`.
1. `h : Ji.Setup213 g L₀ 2 d V` from `hZ`, `hZ.isProper`, `hdim`, `Ji.containsVeronese_top hL₀`,
   `d ≥ 2`, `Or.inl hd`; `FiniteDimensional k V` (sections of a coherent sheaf on a proper scheme;
   grep `FiniteDimensional` + `globalSections` in KLOSDraft/Picard/Ji).
2. `Ji.Setup213.baseChange g K h : Setup213 (bcStruct g K) (bcModule g K L₀) 2 d (Ji.bcSys g K V)`
   and `Ji.closureDim_reducible_add_two_le` give `closureDim {w | ¬IsIrreducible (locus w)} + 2 ≤
   dim (bcSys g K V)`.
3. `b' i := Ji.bcPhi g K V ⟨b i, trivial⟩` is a `K`-basis of `bcSys g K V` (`Ji.bcPhi_injective`
   + `Ji.span_range_bcPhi` + `Ji.finrank_bcSys`: a spanning family of `finrank` many vectors).
4. `codimGE2_of_closureDim_add_two_le` with `b'` and
   `zeroSetOf_bcComb_eq_locus` (`bcRed = {c | Σ cᵢ • b'ᵢ ∈ {w | ¬ IsIrreducible (locus w)}}`).
Pitfall: `Γ(tensorPowModule Z L₀ d, ⊤)` with `kModule g` vs `Stacks.Bertini.globalSections k g _`
(the same type; check the module structures agree, `rfl` expected). -/
theorem codimGE2_bcRed_of_veryAmple (hZ : NPVar Z k g) (hdim : topologicalKrullDim Z = 2)
    (L₀ : Z.Modules) [IsInvertibleModule Z L₀] (hL₀ : KLOS.Ji.IsVeryAmpleModule g L₀)
    {d : ℕ} (hd : 3 ≤ d) :
    letI := kModule g (tensorPowModule Z L₀ (d : ℤ))
    ∀ (r : ℕ) (b : Module.Basis (Fin r) k Γ(tensorPowModule Z L₀ (d : ℤ), ⊤)),
      CodimGE2 (bcRed g (AlgebraicClosure k) (tensorPowModule Z L₀ (d : ℤ)) (fun i => b i)) := by
  classical
  intro r b
  letI := kModule g (tensorPowModule Z L₀ (d : ℤ))
  haveI := hZ.isProper
  haveI := hZ.isIntegral
  haveI : LocallyOfFiniteType g := inferInstance
  haveI := hZ.isLocallyNoetherian
  haveI : FiniteDimensional k (Stacks.Bertini.globalSections k g (tensorPowModule Z L₀ (d : ℤ))) :=
    by
    have : (tensorPowModule Z L₀ (d : ℤ)).IsCoherent :=
      Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible Z _
    have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := g)
      (tensorPowModule Z L₀ (d : ℤ))
    exact LinearEquiv.finiteDimensional
      (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k g _).symm
  let V : KLOS.Bertini.LinSys g (tensorPowModule Z L₀ (d : ℤ)) := ⊤
  haveI : FiniteDimensional k V := inferInstance
  have h := KLOS.Ji.Setup213.top (n := 2) hZ hdim le_rfl hL₀ (by omega) (Or.inl hd)
  have hK := KLOS.Ji.Setup213.baseChange g (AlgebraicClosure k) h
  have hcl := KLOS.Ji.closureDim_reducible_add_two_le hK
  let b₀ : Module.Basis (Fin r) k V := b.map (LinearEquiv.ofTop ⊤ rfl).symm
  have hr : Module.finrank k V = r := by simp [Module.finrank_eq_card_basis b₀]
  have hsp : ⊤ ≤ Submodule.span (AlgebraicClosure k)
      (Set.range fun i => KLOS.Ji.bcPhi g (AlgebraicClosure k) V (b₀ i)) := by
    rw [← KLOS.Ji.span_range_bcPhi g (AlgebraicClosure k) (V := V)]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    have hv : v ∈ Submodule.span k (Set.range b₀) := by
      rw [b₀.span_eq]; trivial
    induction hv using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span (by obtain ⟨i, rfl⟩ := hz; exact ⟨i, rfl⟩)
    | zero => simpa using Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [map_smulₛₗ]
      exact Submodule.smul_of_tower_mem _ _ ha
  have hcard : Fintype.card (Fin r) = Module.finrank (AlgebraicClosure k)
      (KLOS.Ji.bcSys g (AlgebraicClosure k) V) := by
    rw [KLOS.Ji.finrank_bcSys, hr]; simp
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hsp hcard
  let b' := Module.Basis.mk hli hsp
  have key := codimGE2_of_closureDim_add_two_le
    {w : KLOS.Ji.bcSys g (AlgebraicClosure k) V | ¬ IsIrreducible (KLOS.Bertini.locus w)} hcl b'
  convert key using 2
  ext c
  simp only [bcRed, Set.mem_setOf_eq]
  rw [show (fun i => (b i : Γ(tensorPowModule Z L₀ (d : ℤ), ⊤))) =
    fun i => KLOS.Bertini.sec (b₀ i) from rfl, zeroSetOf_bcComb_eq_locus]
  simp [b']

end KLOS.Lsim.Dense

end
