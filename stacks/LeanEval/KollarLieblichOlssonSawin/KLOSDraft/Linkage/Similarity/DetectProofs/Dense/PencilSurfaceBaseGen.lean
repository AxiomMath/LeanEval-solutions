module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Generic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Step

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Genericity of the sections avoiding a finite set of closed points

If `L` is globally generated, then the set of sections `τ` whose zero set misses a given finite set
of closed points is `IsGeneric` (model: `Avoid.isGeneric_disjoint`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

section Gen

variable {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] {k : Type u} [Field k]
  [Infinite k] (g : Z ⟶ Spec (.of k)) [IsProper g]
  (L : Z.Modules) [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L]
  [FiniteDimensional k (Stacks.Bertini.globalSections k g L)]

theorem isGeneric_avoid_finite (Bad : Set Z) (hfin : Bad.Finite) (hcl : IsClosed Bad)
    (hbpf : ∀ z : Z, ∃ s : Γ(L, ⊤), z ∉ zeroSetOf L s) :
    IsGeneric g (fun _ : Fin 1 => L) {t | Disjoint (zeroSetOf L (t 0)) Bad} := by
  have hset : ∀ t : (∀ _ : Fin 1, Γ(L, ⊤)),
      ciSet (fun _ : Fin 1 => L) t = zeroSetOf L (t 0) := by
    intro t
    ext x
    simp [ciSet]
  haveI : ∀ _ : Fin 1, FiniteDimensional k (Stacks.Bertini.globalSections k g L) := fun _ => inferInstance
  have hgood : ∃ s : (∀ _ : Fin 1, Γ(L, ⊤)), Disjoint (ciSet (fun _ : Fin 1 => L) s) Bad := by
    classical
    haveI : Finite Bad := hfin.to_subtype
    letI := kModule g L
    obtain ⟨s, hs⟩ := KLOS.exists_notMem_of_ne_top (k := k)
      (fun z : Bad => Avoid.zeroAtSubmodule g L z.1) (fun z h => by
        obtain ⟨t, ht⟩ := hbpf z.1
        exact ht ((Avoid.mem_zeroAtSubmodule g L).1 (h ▸ Submodule.mem_top (x := t))))
    refine ⟨fun _ => s, ?_⟩
    rw [hset, Set.disjoint_right]
    intro z hz hzs
    exact hs ⟨z, hz⟩ ((Avoid.mem_zeroAtSubmodule g L).2 hzs)
  have := Avoid.isGeneric_disjoint g (fun _ : Fin 1 => L) Bad hcl hgood
  simpa only [hset] using this

theorem isGeneric_univ' {Y : Scheme.{u}} {k : Type u} [Field k] (g : Y ⟶ Spec (.of k))
    {ι : Type} [Finite ι] (M : ι → Y.Modules)
    (hfd : ∀ i, letI := kModule g (M i); FiniteDimensional k Γ(M i, ⊤)) :
    IsGeneric g M Set.univ :=
  ⟨fun i => letI := kModule g (M i); haveI := hfd i; Module.finrank k Γ(M i, ⊤),
   fun i => letI := kModule g (M i); haveI := hfd i; Module.finBasis k Γ(M i, ⊤),
   1, one_ne_zero, fun _ _ => Set.mem_univ _⟩

end Gen

section FD

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- Global sections of a power of an invertible sheaf on an `NPVar` are finite dimensional
(same as `Dense.finiteDimensional_Γ`, restated here to avoid an import cycle). -/
theorem finiteDimensional_Γ_tpow' (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m : ℕ) :
    FiniteDimensional k (Stacks.Bertini.globalSections k f (tpow X A m)) := by
  haveI := hX.isProper
  have : (tpow X A m).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := f)
    (tpow X A m)
  exact LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm

theorem finiteDimensional_Γ_tpow (hX : NPVar X k f) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (m : ℕ) :
    letI := kModule f (tpow X A m); FiniteDimensional k Γ(tpow X A m, ⊤) :=
  finiteDimensional_Γ_tpow' hX A m

end FD

end KLOS.Lsim.Dense

end
