module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.SchemeLEProofs.CurveGenProofs.ChartBuild

set_option maxSynthPendingDepth 3

/-!
# Charts of a curve trivialising an invertible module, and fibres of global sections

Scheme-level translations for `exists_family_curve`:

* `exists_fibre_functional`: for a point `y` of `Y` there is a `k`-linear map `ev` from the global
  sections of `N` to a `k`-vector space (the fibre `N_y/𝔪_y N_y`) whose kernel is the set of sections
  vanishing at `y`.
* `exists_chart`: for a nonzero global section `e` of an invertible module `N` on an integral
  proper curve `Y` there is a nonempty affine open `Spec B ⊂ Y_e` with cofinite image on which `e`
  trivialises `N`: every global section `s` is `φ(s)·e` with `φ(s) ∈ B = Γ(Spec B, 𝒪)`, and `s`
  vanishes at the point `p ∈ Spec B` iff `φ(s) ∈ p`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Link.SLE.Gen

open KLOS.Link.Lift

variable {k : Type u} [Field k]

/-- The fibre of an invertible module at a point `y` as the target of a `k`-linear evaluation. -/
theorem exists_fibre_functional {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) (N : Y.Modules)
    [IsInvertibleModule Y N] (y : Y) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
      (ev : Stacks.Bertini.globalSections k g N →ₗ[k] V),
      ∀ s : Stacks.Bertini.globalSections k g N,
        y ∈ KLOS.Bertini.zeroLocus N (secA s) ↔ ev s = 0 := by
  let Wy : Submodule k (Stacks.Bertini.globalSections k g N) :=
    { carrier := {s | y ∈ KLOS.Bertini.zeroLocus N (secA s)}
      add_mem' := by
        intro s t hs ht
        simp only [Set.mem_setOf_eq] at hs ht ⊢
        rw [← compl_nonvanishingLocus_eq N] at hs ht ⊢
        intro hy
        rcases Stacks.Ample.nonvanishingLocus_add_subset N (secA s) (secA t) hy with h | h
        · exact hs h
        · exact ht h
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        rw [← compl_nonvanishingLocus_eq N]
        have h0 : secA (0 : Stacks.Bertini.globalSections k g N) = (0 : Γ(N, ⊤)) := rfl
        rw [h0, Stacks.Ample.nonvanishingLocus_zero]
        simp
      smul_mem' := by
        intro c s hs
        simp only [Set.mem_setOf_eq] at hs ⊢
        rw [← compl_nonvanishingLocus_eq N] at hs ⊢
        intro hy
        exact hs (nonvanishingLocus_smul_k_subset g N c s hy) }
  refine ⟨_, inferInstance, inferInstance, Wy.mkQ, fun s => ?_⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- A chart of a proper integral curve trivialising `N` by a nonzero section `e`. -/
theorem exists_chart {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsProper g]
    (hdim : topologicalKrullDim Y = 1) (N : Y.Modules) [IsInvertibleModule Y N]
    (e : Stacks.Bertini.globalSections k g N) (he : e ≠ 0) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B)
      (_ : Algebra.FiniteType k B) (σ : PrimeSpectrum B → Y)
      (φ : Stacks.Bertini.globalSections k g N →ₗ[k] B),
      Algebra.trdeg k (FractionRing B) = 1 ∧ φ e = 1 ∧ (Set.range σ)ᶜ.Finite ∧
      ∀ (s : Stacks.Bertini.globalSections k g N) (p : PrimeSpectrum B),
        σ p ∈ KLOS.Bertini.zeroLocus N (secA s) ↔ φ s ∈ p.asIdeal :=
  exists_chart_aux g hdim N e he

end KLOS.Link.SLE.Gen

end
