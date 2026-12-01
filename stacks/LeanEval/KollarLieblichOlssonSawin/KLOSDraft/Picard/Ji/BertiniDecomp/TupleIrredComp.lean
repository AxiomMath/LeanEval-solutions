module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMAssemble
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Descent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.TupleIrredAlgClosed
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine

set_option maxSynthPendingDepth 3

/-!
# Components of the base change as ample base point free models (helper for `TupleIrred`)

For `X` integral proper over `k`, `L` ample, `V ⊆ Γ(X, L)` base point free, `K = k̄` and `C` an
irreducible component of `X_K`: the integral proper `K`-scheme `Y = C_red` with the restricted
ample line bundle `L|_Y` and the base point free `K`-linear system `W = c(V)·K`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits
  KLOS.Bertini KLOS.Bertini.CM

universe u

namespace KLOS.Ji.TupleIrred

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem exists_component_model_ample [CharZero k] [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L)
    (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (hV : IsBaseFree V)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (C : Set (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme))
    (hC : C ∈ irreducibleComponents
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of K)) (_ : IsIntegral Y) (_ : IsProper g)
      (ι : Y ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (_ : IsClosedImmersion ι) (L' : Y.Modules) (_ : IsInvertibleModule Y L')
      (_ : Scheme.Modules.IsAmple Y L')
      (W : KLOS.Bertini.LinSys g L') (_ : FiniteDimensional K W) (_ : IsBaseFree W) (c : V → W),
      Set.range ι.base = C ∧ topologicalKrullDim Y = topologicalKrullDim X ∧
        (∀ v w, c (v + w) = c v + c w) ∧ (∀ (a : k) v, c (a • v) = algebraMap k K a • c v) ∧
        Submodule.span K (Set.range c) = ⊤ ∧
        (∀ s : V, ι.base '' locus (c s) =
          C ∩ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base ⁻¹' locus s) := by
  classical
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : Algebra.IsAlgebraic k K := IsAlgClosure.isAlgebraic
  have hCc : IsClosed C := isClosed_of_mem C hC
  haveI := compSub_isIntegral C hC
  haveI : FiniteDimensional K (Stacks.Bertini.globalSections K (compHom C hCc) (compModule C hCc L)) :=
    finiteDimensional_comp_sections C hCc
  have hloc : ∀ s : V, (compι C hCc).base '' locus (cOf C hCc V s) =
      C ∩ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base ⁻¹' locus s := by
    intro s
    show (compι C hCc).base '' KLOS.Bertini.zeroLocus (compModule C hCc L)
      (cmap C hCc L (s : Stacks.Bertini.globalSections k f L) : Γ(compModule C hCc L, ⊤)) = _
    rw [zeroLocus_cmap]
    have h1 : (compToX C hCc).base ⁻¹' KLOS.Bertini.zeroLocus L ((s : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
        (compι C hCc).base ⁻¹' ((pX f K).base ⁻¹' KLOS.Bertini.zeroLocus L
          ((s : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤))) := rfl
    rw [h1, Set.image_preimage_eq_inter_range, range_compι, Set.inter_comm]
    rfl
  haveI : IsAffineHom (compToX C hCc) := inferInstance
  haveI : QuasiCompact (compHom C hCc) := inferInstance
  haveI : CompactSpace (compSub C hCc) := QuasiCompact.compactSpace_of_compactSpace (compHom C hCc)
  refine ⟨compSub C hCc, compHom C hCc, inferInstance, inferInstance, compι C hCc, inferInstance,
    compModule C hCc L, inferInstance, ?_, cW C hCc V, inferInstance, ?_, cOf C hCc V,
    range_compι C hCc, dim_comp_eq C hC, ?_, ?_, ?_, hloc⟩
  · exact Scheme.Modules.isAmple_pullback_of_isAffineHom (compToX C hCc) L hL
  · intro y
    obtain ⟨s, hs, hy⟩ := hV ((compToX C hCc).base y)
    refine ⟨sec (cOf C hCc V ⟨s, hs⟩),
      (cOf C hCc V ⟨s, hs⟩).2, fun hmem => hy ?_⟩
    have : (compι C hCc).base y ∈ (compι C hCc).base '' locus (cOf C hCc V ⟨s, hs⟩) :=
      ⟨y, hmem, rfl⟩
    rw [hloc] at this
    exact this.2
  · intro v w
    exact Subtype.ext (cmap_add C hCc _ _)
  · intro a v
    exact Subtype.ext (cmap_smul C hCc a _)
  · rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨x, hx⟩ := x
    refine Submodule.span_induction (p := fun x hx => (⟨x, hx⟩ : cW C hCc V) ∈
      Submodule.span K (Set.range (cOf C hCc V))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, rfl⟩
      exact Submodule.subset_span ⟨s, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y hx hy hxm hym
      exact Submodule.add_mem _ hxm hym
    · intro a x hx hxm
      exact Submodule.smul_mem _ a hxm


/-- Spanning lifts from a single semilinear map to tuples. -/
theorem span_range_pi_eq_top {k K : Type*} [Field k] [Field K] [Algebra k K] {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module K W] (c : V → W)
    (hadd : ∀ v w, c (v + w) = c v + c w) (hsmul : ∀ (a : k) v, c (a • v) = algebraMap k K a • c v)
    (hspan : Submodule.span K (Set.range c) = ⊤) (n : ℕ) :
    Submodule.span K (Set.range fun (v : Fin n → V) (i : Fin n) => c (v i)) = ⊤ := by
  classical
  have hc0 : c 0 = 0 := by
    have := hadd 0 0
    simpa using this
  rw [Submodule.eq_top_iff']
  intro τ
  have hsing : ∀ (i : Fin n) (w : W), Pi.single i w ∈
      Submodule.span K (Set.range fun (v : Fin n → V) (i : Fin n) => c (v i)) := by
    intro i w
    have hw : w ∈ Submodule.span K (Set.range c) := by rw [hspan]; trivial
    refine Submodule.span_induction (p := fun w _ => Pi.single i w ∈
      Submodule.span K (Set.range fun (v : Fin n → V) (i : Fin n) => c (v i))) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨v, rfl⟩
      refine Submodule.subset_span ⟨Pi.single i v, ?_⟩
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h, hc0]
    · simp
    · intro x y _ _ hx hy
      rw [Pi.single_add]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have : Pi.single i (a • x) = a • (Pi.single i x : Fin n → W) := by
        rw [Pi.single_smul]
      rw [this]; exact Submodule.smul_mem _ a hx
  have : τ = ∑ i, Pi.single i (τ i) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => hsing i _

/-- **Iterated Bertini irreducibility, integral case.**  `X` integral proper over `k` of
characteristic `0`, `L` ample, `V` base point free, `c + 1 ≤ dim X`: a general `c`-tuple cuts `X`
in an irreducible set.  (Pass to a component `C` of `X_{k̄}`, apply the algebraically closed case
to its ample base point free model and descend the polynomial; Galois descent of irreducibility.) -/
theorem isGeneral_irreducible_tuple_integral [CharZero k] [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (c : ℕ) (hc : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    IsGeneral (k := k) (V := Fin c → V) (fun τ => IsIrreducible (⋂ i, locus (τ i) : Set X)) := by
  classical
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · refine isGeneral_true _ fun τ => ?_
    rw [Set.iInter_of_empty]
    exact IrreducibleSpace.isIrreducible_univ X
  let K := AlgebraicClosure k
  haveI : IsAlgClosure k K := inferInstance
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Nonempty (baseChange f K) := by
    have hs : Function.Surjective
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base :=
      (inferInstance : Surjective (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))))).surj
    obtain ⟨x⟩ : Nonempty X := inferInstance
    obtain ⟨y, _⟩ := hs x
    exact ⟨y⟩
  obtain ⟨y⟩ : Nonempty (baseChange f K) := inferInstance
  have hC : irreducibleComponent y ∈ irreducibleComponents (baseChange f K) :=
    irreducibleComponent_mem_irreducibleComponents y
  obtain ⟨Y, g, hY, hg, ι, hι, L', hL', hamp, W, hW, hWb, cm, hrange, hdimY, hadd, hsmul, hspan,
    hlocus⟩ := exists_component_model_ample f hL V hV K _ hC
  have hcY : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Y := hdimY ▸ hc
  obtain ⟨FW, hFW0, hFW⟩ := isGeneral_irreducible_tuple_algClosed hamp W hWb c hcY
  obtain ⟨F, hF0, hF⟩ := exists_poly_of_semilinear_span (k := k) (K := K)
    (V := Fin c → V) (W := Fin c → W) (fun v i => cm (v i))
    (fun v w => by funext i; exact hadd _ _)
    (fun a v => by funext i; exact hsmul _ _)
    (span_range_pi_eq_top cm hadd hsmul hspan c) FW hFW0
  refine ⟨F, hF0, fun s hs => ?_⟩
  have hirr := hFW (fun i => cm (s i)) (hF s hs)
  have hZ : IsClosed (⋂ i, locus (s i) : Set X) :=
    isClosed_iInter fun i => (zeroSchemeOfSection X L (sec (s i))).support.isClosed
  refine irreducible_of_irreducible_component_inter f K _ hZ _ hC ?_
  have key : irreducibleComponent y ∩ baseChangeProj f K ⁻¹' (⋂ i, locus (s i) : Set X) =
      ι.base '' (⋂ i, locus (cm (s i)) : Set Y) := by
    have hinj : Function.Injective ι.base := ι.isClosedEmbedding.injective
    have hmem : ∀ i (z : Y), z ∈ locus (cm (s i)) ↔ baseChangeProj f K (ι.base z) ∈ locus (s i) := by
      intro i z
      have := Set.ext_iff.1 (hlocus (s i)) (ι.base z)
      rw [hinj.mem_set_image] at this
      rw [this]
      exact ⟨fun h => h.2, fun h => ⟨hrange ▸ ⟨z, rfl⟩, h⟩⟩
    ext x
    constructor
    · rintro ⟨hxC, hx⟩
      rw [← hrange] at hxC
      obtain ⟨z, rfl⟩ := hxC
      exact ⟨z, Set.mem_iInter.2 fun i => (hmem i z).2 (Set.mem_iInter.1 hx i), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hrange ▸ ⟨z, rfl⟩, Set.mem_iInter.2 fun i => (hmem i z).1 (Set.mem_iInter.1 hz i)⟩
  rw [key]
  exact hirr.image _ ι.base.hom.continuous.continuousOn

end KLOS.Ji.TupleIrred

end
