module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceKerPair
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPairProof
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDecomp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.AbelianSchemeOfVariety
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridgeAux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadHomMul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceBridgeMainAux

set_option maxSynthPendingDepth 3

/-!
# D5: bridge from the Chow trace over `k̄` to the `TraceData` of NTD (the two bridge theorems)

Moved here from `TraceBridge.lean` (statements unchanged) because the proofs need `TraceRebase`,
which imports `TraceBridge`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k]

/-- **Spreading out of the constant pair (EGA IV §8).** A maximal constant pair `(B, τ)` of `J̄`
over `k̄` descends to a finite extension `k₁ ⊆ k̄` of `k`: there is a `TraceData f J` (an abelian
variety `B₁/k₁` and `τ₁ : B₁ × U → J`) with generically finite kernel and an embedding
`ι₀ : k₁ → k̄` such that `B ≅ (B₁)_{k̄}` on `k̄`-points (`e`).
*Open point for whoever proves it:* also state that `e` carries `τ₁` to `τ` (compatibility of
`Tr.τSec`/`traceAt` under `ι₀`); this requires conversion between `Sec f J k̄` and `PtsAt J̄ …`. -/
theorem descend_constantPair [CharZero k] (f : k[X]) (hf : f ≠ 0)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J]
    (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
    [IsDomain (kbar ⊗[k] Localization.Away f)] [Algebra.Smooth kbar (kbar ⊗[k] Localization.Away f)]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun kbar (kbar ⊗[k] Localization.Away f)).obj B ⟶ (Jbar kbar J))
    (hτ : @IsMaxConstantPair' kbar _ (kbar ⊗[k] Localization.Away f) _ _
      (Jbar kbar J) (Jbar.grp kbar J) B _ τ) :
    ∃ (Tr : TraceData f J) (ι₀ : Tr.k₁ →ₐ[k] kbar), GenericKernelFinite Tr ∧
      Nonempty (PtsAt Tr.B ι₀.toRingHom ≃* constPts B kbar) := by
  haveI : IsAbelianVariety kbar B := hτ.isConstantPair.abelianVariety
  haveI : IsMonHom τ := hτ.isConstantPair.isMonHom
  let τ' : Bbc k kbar (Localization.Away f) B ⟶ Jbc k kbar (Localization.Away f) J := τ
  haveI : IsMonHom τ' := ‹IsMonHom τ›
  let P' := ptsPairOfSch k kbar (Localization.Away f) J B τ'
  haveI : LocallyOfFinitePresentation J.hom := inferInstance
  haveI : Algebra.FiniteType k (Localization.Away f) := inferInstance
  obtain ⟨k₁, hfd, B₁, g₁, c₁, hab₁, P₁, e, he_nat, he_tau⟩ :=
    spread_pair k kbar (Localization.Away f) J B P'
  haveI := hfd
  haveI := c₁
  haveI := isAbelianScheme_of_isAbelianVariety k₁ B₁
  obtain ⟨Tr, ι₀, e', he'_nat, he'_tau⟩ :=
    exists_traceData_of_ptsPair f J kbar k₁ B₁ P₁ B P' e he_nat he_tau
  have hP : PairGenericKernelFinite P' :=
    pairGKF_ptsPairOfSch (Localization.Away f) J B τ' hτ.isConstantPair.finiteGenericKernel
  refine ⟨Tr, ι₀, genericKernelFinite_of_pair f hf J Tr kbar ι₀ B P' e' he'_tau hP, ?_⟩
  exact ⟨e' (RingHom.id kbar)⟩

/-- **Bridge.** `k` of characteristic `0`, `J` an abelian scheme over `A₀ = k[X]_f`, `k̄/k` an
algebraic closure, `J̄ = J ⊗_{A₀} (k̄ ⊗_k A₀)` over `Ā = k̄ ⊗_k A₀`.  Given a maximal constant pair
`(B, τ)` of `J̄` over `k̄` such that `J̄(Ā) = τB(k̄) · ⟨G⟩` for a finite set `G` of sections, there
is a `TraceData f J` (finite `k₁/k`, `B₁/k₁`, `τ₁`) with generically finite kernel and the
decomposition `s = τ₁(x) · g` of NTD. -/
theorem traceData_of_maxConstantPair [CharZero k] (f : k[X]) (hf : f ≠ 0)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J]
    (kbar : Type u) [Field kbar] [IsAlgClosed kbar] [Algebra k kbar] [Algebra.IsAlgebraic k kbar]
    [IsDomain (kbar ⊗[k] Localization.Away f)] [Algebra.Smooth kbar (kbar ⊗[k] Localization.Away f)]
    (B : Over (Spec (CommRingCat.of kbar))) [GrpObj B] [IsCommMonObj B]
    (τ : (baseChangeFun kbar (kbar ⊗[k] Localization.Away f)).obj B ⟶
      (Jbar kbar J))
    (hτ : @IsMaxConstantPair' kbar _ (kbar ⊗[k] Localization.Away f) _ _
      (Jbar kbar J) (Jbar.grp kbar J) B _ τ)
    (hfg : ∃ G : Finset (Sections ((Jbar kbar J))),
      ∀ s : Sections ((Jbar kbar J)),
        ∃ (a : constPts B kbar) (g : Sections ((Jbar kbar J))),
          g ∈ Subgroup.closure (G : Set _) ∧
          PtsAt.ofSection _ (baseChangeHom (k := kbar) (A := kbar ⊗[k] Localization.Away f) kbar) s =
            traceAt B _ τ a *
              PtsAt.ofSection _ (baseChangeHom (k := kbar) (A := kbar ⊗[k] Localization.Away f) kbar) g) :
    ∃ Tr : TraceData f J, GenericKernelFinite Tr ∧
      ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (ι : Tr.k₁ →ₐ[k] Ω) (s : Sec f J Ω),
        ∃ (x : PtsAt Tr.B ι.toRingHom) (g : Sec f J Tr.k₁),
          s = Tr.τSec Ω ι.toRingHom ι.comp_algebraMap x * SecMap f J ι g := by
  classical
  obtain ⟨Gk, hGk⟩ := exists_Gk_decomp f J kbar B τ hτ hfg
  haveI : LocallyOfFinitePresentation J.hom := inferInstance
  obtain ⟨k₂, -, hfd₂, G', hG'⟩ := exists_G_descends f J kbar Gk ⊥
  haveI := hfd₂
  obtain ⟨Tr, ι₀, ε, hε, hgk, hcompat⟩ := descend_constantPair_ge f hf J kbar B τ hτ k₂
  refine ⟨Tr, hgk, ?_⟩
  let G'' : Finset (Sec f J Tr.k₁) := G'.image (SecMap f J ε)
  have hsub : Subgroup.closure (Gk : Set (Sec f J kbar)) ≤
      (Subgroup.closure (G'' : Set (Sec f J Tr.k₁))).map (SecMap f J ι₀) := by
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨g', hg', hgg⟩ := hG' g hg
    refine ⟨SecMap f J ε g', Subgroup.subset_closure (Finset.mem_image_of_mem _ hg'), ?_⟩
    rw [SecMap_comp, hε, ← hgg]
    rfl
  refine ntd_decomposition f J Tr kbar ι₀ G'' ?_
  intro Ω _ _ _ ι s
  obtain ⟨a', g, hs⟩ := sec_eq_trace_mul_base f J kbar B τ hτ Tr ι₀ hcompat Ω ι s
  obtain ⟨a, g₁, hg₁, hg⟩ := hGk Tr ι₀ hcompat g
  obtain ⟨g₂, hg₂, hg₂eq⟩ := hsub hg₁
  refine ⟨a' * (show PtsAt Tr.B (ι.comp ι₀).toRingHom from PtsAt.map Tr.B ι.toRingHom rfl a),
    g₂, hg₂, ?_⟩
  rw [hs, hg, map_mul, TraceData.τSec_map Tr ι ι₀.toRingHom ι₀.comp_algebraMap
    (ι.comp ι₀).toRingHom (ι.comp ι₀).comp_algebraMap rfl a, ← hg₂eq, SecMap_comp, map_mul, mul_assoc]
  rfl


end KLOS.Descent

end
