module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDetect

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Steps (4)-(5) of 8.5.12 on `X`: the pencil on the surface gives infinitely many good curves

`good_infinite`: if `ι : Zs ⟶ X` is a good model of the complete intersection `Z(s')` and
`(σ, τ)` are sections of `A^{m₁}` whose restrictions to `Zs` form a `PencilData`, then
the set of `u ∈ k` with `consSec A m₁ m' (σ + u τ) s' ∈ GoodSet` is infinite.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem good_infinite (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    {c : ℕ} (hc : c + 2 = n) (xs : Finset (CodimOne X)) (m' : Fin c → ℕ)
    (s' : ∀ j, Γ(tpow X A (m' j), ⊤))
    {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
    (hw : CIWit f ι A m' s' xs) (m₁ : ℕ) (σ τ : Γ(tpow X A m₁, ⊤))
    (wx : xs → CodimOne Zs)
    (hwx : ∀ x, ι '' closure {(wx x).1} = closure {x.1.1} ∩ Set.range ι) (d₀ : CodimOne Zs)
    (P : PencilData (ι ≫ f) (resMod ι A m₁) (resSec ι (tpow X A m₁) σ) (resSec ι (tpow X A m₁) τ)
      (fun i : Option xs => i.elim d₀ wx)) (hbad : P.badDiv = ∅) :
    {u : k | consSec A m₁ m' (σ + algebraMapΓ f u • τ) s' ∈ GoodSet f A m₁ m' xs}.Infinite := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : LocallyOfFiniteType f := by
    haveI := hX.isProper
    infer_instance
  have hn' : topologicalKrullDim X = ((c + 2 : ℕ) : WithBot ℕ∞) := by rw [hn, hc]
  have hfin : topologicalKrullDim X ≠ ⊤ := by
    rw [hn]
    intro h
    have : ((n : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := h
    exact ENat.coe_ne_top n (WithBot.coe_injective this)
  haveI : CompactSpace Zs := by
    haveI := hw.npvar.isProper
    exact QuasiCompact.compactSpace_of_compactSpace (ι ≫ f)
  obtain ⟨N, hNinf, hN⟩ := pencil_detects hw.npvar hw.dim2 P hbad
  refine hNinf.mono fun u hu => ?_
  obtain ⟨huG, hdet⟩ := hN u hu
  haveI := (P.hG u huG).1
  haveI := (P.hG u huG).2.1
  haveI := (P.hG u huG).2.2.1
  set mem := memι (ι ≫ f) (resMod ι A m₁) (resSec ι (tpow X A m₁) σ) (resSec ι (tpow X A m₁) τ) u
    with hmem
  have hset : ciSet (curveFam A m₁ m') (consSec A m₁ m' (σ + algebraMapΓ f u • τ) s') =
      ι '' Set.range mem := by
    rw [← image_zeroSetOf_resSec A m₁ m' _ s' ι hw.range_eq, resSec_pencil, hmem, memι,
      range_zeroScheme_subschemeι]
  have hemb : Topology.IsEmbedding (ι ∘ mem) :=
    (ι.isClosedEmbedding.comp mem.isClosedEmbedding).isEmbedding
  have hrange : ι '' Set.range mem = Set.range (ι ∘ mem) := (Set.range_comp ι mem).symm
  show IsIrreducible _ ∧ _ ∧ _
  rw [hset]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrange]
    have := (IrreducibleSpace.isIrreducible_univ (KLOS.pencilMember (resMod ι A m₁)
      (resSec ι (tpow X A m₁) σ) (resSec ι (tpow X A m₁) τ) u (ι ≫ f))).image (ι ∘ mem)
      (ι.continuous.comp mem.continuous).continuousOn
    rwa [Set.image_univ] at this
  · rw [hrange, ← Stacks.Algebraization.topologicalKrullDim_eq_of_isEmbedding hemb rfl]
    have := AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1
      (mem ≫ (ι ≫ f))
    simpa using this
  · intro x hx
    have h1 := hdet (some ⟨x, hx⟩)
    refine detects_transfer ι hfin hw.lef x (wx ⟨x, hx⟩) (hwx ⟨x, hx⟩) (Set.range mem) ?_ ?_ h1
    · rintro t ⟨y, rfl⟩
      have hyV : mem y ∈ (P.V : Set Zs) := (P.hG u huG).2.2.2 ⟨y, rfl⟩
      rw [P.hV] at hyV
      exact regular_of_ci A m' s' ι xs hn' hw _ hyV
    · exact member_not_subset P u huG (some ⟨x, hx⟩)

end KLOS.Lsim.Dense

end
