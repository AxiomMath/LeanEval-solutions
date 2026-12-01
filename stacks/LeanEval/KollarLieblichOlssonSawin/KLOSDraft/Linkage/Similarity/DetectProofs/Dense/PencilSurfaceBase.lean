module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseLeaf
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIDefs

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B1 of `surface_pencil_uniform`: base locus and private base points (G5)

Let `σ` be a section of `L = A^{m₁}|_S` (`S` a good surface, `a₁ ∣ m₁ ≥ M₂`, so `L` is very ample)
with `Z(σ) = ⋃ closure {c i}`, `c` injective on codimension-one points.  For general `τ`:

* `τ` does not vanish at the generic point of any `closure {c i}` (nonzero polynomial: `L` is
  globally generated), so `Z(σ) ∩ Z(τ)` is a finite set of closed points;
* `τ` does not vanish at the finitely many points of `closure {c i} ∩ closure {c i'}`, `i ≠ i'`
  (distinct integral curves meet in finitely many points; `L` is bpf), and `τ|_{C_i}` is a
  nonzero section of the ample line bundle `L|_{C_i}` on the integral projective curve `C_i`,
  so it has a zero on `C_i` (else `L|_{C_i}` is trivial, not ample), necessarily off the other
  components: a private base point (this is the gap G5 of the book).

The generic set does not depend on `c`: the `closure {c i}` are the irreducible components of
`Z(σ)` (pure of codimension one, incomparable), hence determined by `σ`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- Base-locus facts for the pencil `(σ', τ')`, generic `τ'`. -/
def BaseQ (xs : Finset (CodimOne X)) (m₁ : ℕ) : Prop :=
  ∀ σ' : Γ(resMod ι A m₁, ⊤), ∃ G' : Set (∀ _ : Fin 1, Γ(resMod ι A m₁, ⊤)),
    IsGeneric (ι ≫ f) (fun _ : Fin 1 => resMod ι A m₁) G' ∧
    ∀ τ' ∈ G', ∀ c : Option xs → CodimOne Zs, PencilShape (resMod ι A m₁) σ' c →
      BaseFacts (resMod ι A m₁) σ' (τ' 0) c

/-- Per-surface wiring of leaf B1: on a good surface (`NPVar`, dimension `2`) with `A^{m₁}` globally
generated and ample, `BaseQ` holds.  Uses `curve_zero_of_ample` (ampleness on the curves) and
the topological/combinatorial core `exists_bad_set`, and `isGeneric_avoid_finite`. -/
theorem baseQ_of_good (hX : NPVar X k f) (hA : Scheme.Modules.IsAmple X A)
    (hZ : NPVar Zs k (ι ≫ f)) (hdim : topologicalKrullDim Zs = 2) (xs : Finset (CodimOne X))
    (m₁ : ℕ) (hm : 1 ≤ m₁) (hgg : KLOS.Ji.CIA.GG A m₁) : BaseQ (f := f) ι A xs m₁ := by
  haveI : Infinite k := by haveI := hX.charZero; infer_instance
  haveI := hZ.isProper
  haveI : IsNoetherian Zs := isNoetherian_of_isProjectiveHom hZ.proj
  haveI : TopologicalSpace.NoetherianSpace Zs := inferInstance
  haveI := finiteDimensional_Γ_res' ι A hX m₁
  have hampleX : Scheme.Modules.IsAmple X (tpow X A m₁) := KLOS.Ji.CIA.isAmple_tpow A hA hm
  have hampleZ : Scheme.Modules.IsAmple Zs (resMod ι A m₁) :=
    Scheme.Modules.isAmple_pullback_of_isClosedImmersion ι _ hampleX
  have hbpf : ∀ z : Zs, ∃ s : Γ(resMod ι A m₁, ⊤), z ∉ zeroSetOf (resMod ι A m₁) s := by
    intro z
    obtain ⟨κ, hκ⟩ := hgg (ι z)
    refine ⟨resSec ι (tpow X A m₁) κ, ?_⟩
    rw [zeroSetOf_resSec]
    intro h
    exact h hκ
  have hdim' : topologicalKrullDim Zs ≤ 2 := hdim.le
  have hz := curve_zero_of_ample hZ hdim (resMod ι A m₁) hampleZ
  intro σ'
  by_cases hex : ∃ c : Option xs → CodimOne Zs, PencilShape (resMod ι A m₁) σ' c
  · obtain ⟨c₀, h₀⟩ := hex
    obtain ⟨Bad, hfin, hcl, hmain⟩ := exists_bad_set (resMod ι A m₁) hdim' hz σ' c₀ h₀
    have hclosed : IsClosed Bad := by
      have : Bad = ⋃ p ∈ Bad, ({p} : Set Zs) := by simp
      rw [this]
      exact hfin.isClosed_biUnion fun p hp => hcl p hp
    refine ⟨_, isGeneric_avoid_finite (ι ≫ f) (resMod ι A m₁) Bad hfin hclosed hbpf, ?_⟩
    intro τ' hτ' c hc
    exact hmain (τ' 0) hτ' c hc
  · refine ⟨_, isGeneric_avoid_finite (ι ≫ f) (resMod ι A m₁) ∅ Set.finite_empty isClosed_empty hbpf, ?_⟩
    intro τ' _ c hc
    exact (hex ⟨c, hc⟩).elim

/-- **Leaf B1.** Finite base locus and private base points, uniformly on general surfaces. -/
theorem surface_base_locus
(hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X))
    : SurfUniform (c := c) f A xs (fun Zs _ _ ι _ m₁ => BaseQ (f := f) ι A xs m₁) := by
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  obtain ⟨M₀, hM₀⟩ := KLOS.Ji.CIA.exists_gg hX A hA
  refine ⟨1, one_pos, 0, fun m' _ => ⟨max M₀ 1, Set.univ, ?_, ?_⟩⟩
  · exact isGeneric_univ' f _ (fun j => finiteDimensional_Γ_tpow hX A (m' j))
  · intro s' _ Zs _ _ ι _ hw m₁ hm _
    exact baseQ_of_good ι A hX hA hw.npvar hw.dim2 xs m₁ ((le_max_right _ _).trans hm)
      (hM₀ m₁ ((le_max_left _ _).trans hm))

end KLOS.Lsim.Dense

end
