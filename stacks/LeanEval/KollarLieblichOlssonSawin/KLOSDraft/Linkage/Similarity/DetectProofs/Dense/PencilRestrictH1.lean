module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1Koszul

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The Koszul + Serre-vanishing leaf for `restrict_surj`, in `H¹` form

`ci_h1_vanishing` is the precisely stated remaining content of `restrict_surj`: uniform (in the
section tuple `s'` with a good model) vanishing of `H¹(X, ℐ_{Zs} ⊗ A^{m₁})` for `m₁ ≥ M₁`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Leaf (Koszul + Serre vanishing, `H¹` form, uniform in `s'`).**

For `m' : Fin c → ℕ` there is `M₁` such that for every `s'` with a good model `ι : Zs ⟶ X`
(`CIWit`) and every `m₁ ≥ M₁`, `H¹(X, ℐ_{Zs} ⊗ A^{m₁}) = 0`, where `ℐ_{Zs}` is the ideal sheaf of
the closed immersion `ι`.

Proof (TRUE; not formalized): write `ℐ_i = (Z(s'_1),…,Z(s'_i))`, `Q_i = 𝒪_X/ℐ_i`.  Since `X` is
Cohen-Macaulay along `Zs = Z(ℐ_c)` with `ht = c` (`dim X = c+2`, `dim Zs = 2`, `X` of finite type
over a field), `s'_i` is a nonzerodivisor on `Q_{i-1}` near `Zs`, and `Q_{i-1}` is supported on
`Zs_{i-1}`; off `Zs`, the `s'_j` generate the unit ideal so `Q_c = ι_*𝒪_{Zs}`; hence
`0 → Q_{i-1} ⊗ A^{-m'_i} → Q_{i-1} → Q_i → 0` is exact (the Koszul complex).  By induction on `i`,
using Serre vanishing on `X` for the coherent sheaf `𝒪_X` and the long exact sequence,
`H^j(Q_i ⊗ A^m) = 0` for all `j ≥ 1` and `m ≥ N + Σ_{l ≤ i} m'_l`, `N` the Serre vanishing bound
for `𝒪_X` in degrees `1..c+1`.  Finally `H¹(ℐ_c ⊗ A^m)` sits between `H⁰(Q_c ⊗ A^m)`'s cokernel from
`H⁰(A^m)` ... equivalently the composite `H⁰(A^m) ↠ H⁰(Q_1 A^m) ↠ ⋯ ↠ H⁰(Q_c A^m)` is onto,
each step because `H¹(Q_{i-1} ⊗ A^{m - m'_i}) = 0`. -/
theorem ci_h1_vanishing (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (m' : Fin c → ℕ) :
    ∃ M₁ : ℕ, ∀ (xs : Finset (CodimOne X)) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))
      (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
      [IsClosedImmersion ι], CIWit f ι A m' s' xs →
      ∀ m₁ : ℕ, M₁ ≤ m₁ →
        haveI : Stacks.Ample.IsInvertibleModule X (tpow X A m₁) :=
          Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ _ _
        Limits.IsZero (((moduleGlobalSections X).rightDerived 1).obj
          ((((Stacks.SheafOfModules.Tensor.sheafTensor
            ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj
              (Stacks.ClosedImmersion.idealSheaf ι.toLRSHom.toShHom)).obj (tpow X A m₁)))) := by
  haveI := hX.isProper
  obtain ⟨N, hN⟩ := Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple A f hA
    (SheafOfModules.unit X.ringCatSheaf)
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  refine ⟨N + ∑ j, m' j, fun xs s' Zs _ _ ι _ hι m₁ hm₁ => ?_⟩
  obtain ⟨Z, hZ, ⟨eZ⟩, hS⟩ := koszul_filtration hX n hn A c hc m' xs s' Zs ι hι
  have key := chain_vanishing_down (moduleGlobalSections X) c (N + ∑ j, m' j)
    (fun p m => twT X A (Z p) m)
    (fun p m => ⨁ fun J : {J : Finset (Fin c) // J.card = p} =>
      twT X A (SheafOfModules.unit X.ringCatSheaf) (m - ∑ j ∈ J.1, m' j))
    (fun m => by
      exact Limits.IsZero.obj (Functor.map_isZero (Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩) hZ) _)
    (fun p hp1 hpc m hm j hj =>
      isZero_rightDerived_biproduct _ _ j fun J => by
        refine hN _ j ?_ hj
        have : ∑ i ∈ J.1, m' i ≤ ∑ i, m' i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega)
    (fun p hp1 hpc m hm => by
      obtain ⟨S, hS', h1, h2, h3⟩ := hS p hp1 hpc m (by omega)
      exact ⟨S, hS', h1, h3, h2⟩)
    1 le_rfl (by omega) m₁ hm₁ 1 le_rfl
  exact key.of_iso ((moduleGlobalSections X).rightDerived 1 |>.mapIso <|
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).mapIso eZ |>.app _).symm)

end KLOS.Lsim.Dense

end
