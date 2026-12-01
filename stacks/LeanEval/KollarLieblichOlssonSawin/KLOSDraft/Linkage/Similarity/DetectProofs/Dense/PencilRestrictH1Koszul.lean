module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1Chain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The Koszul filtration of the ideal of a good complete intersection

Proved from the sheaf-level Koszul complex `⋀^• (⨁_j (A^{m'_j})^∨)` of the cosection `(ev_{s'_j})_j`
(Stacks `koszulChainComplex`), see `PencilRestrictH1KoszulMain.lean` (abstract wiring: exact complex
to short exact sequences and twisting by the exact functor `- ⊗ A^m`) and
`PencilRestrictH1KoszulAssemble.lean` (exactness via the stalkwise criterion of StacksDraft,
`Im(⋀¹ ⟶ ⋀⁰) ≅ ℐ_ι`).  The local inputs are in `PencilRestrictH1KoszulShape.lean` (exterior
powers of sums of line bundles), `...Frame.lean` (local frames), `...Reg.lean` / `...Ring.lean`
(Cohen-Macaulay regularity and the dimension count).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Leaf (sheaf-level Koszul filtration of a good complete intersection).**

For `s'` with a good model `ι : Zs ⟶ X` (`CIWit`) there are `𝒪_X`-modules `Z_1, …, Z_{c+1}` with
`Z_{c+1} = 0`, `Z_1 ≅ ℐ_{Zs}` (the ideal sheaf of `ι`), and for `1 ≤ p ≤ c` and `m ≥ Σ m'_j`
a short exact sequence
`0 → Z_{p+1} ⊗ A^m → (⊕_{|J| = p} 𝒪_X ⊗ A^{m - m'_J}) → Z_p ⊗ A^m → 0`, `m'_J = Σ_{j ∈ J} m'_j`.

Proof (TRUE; not formalized): let `K_p = ⊕_{|J|=p} A^{-m'_J}` be the Koszul complex of the sections
`s'_j : A^{-m'_j} → 𝒪_X`, and `Z_p = Im(K_p → K_{p-1}) ⊆ K_{p-1}` (`Z_{c+1} = ker(K_c → K_{c-1})`,
`Z_1 = Im(K_1 → 𝒪_X) = ⟨s'⟩ = ℐ_{Zs}` by `ker_eq`).  The Koszul complex is exact: at a point `x ∈ Zs`
(`range_eq`) the ring `𝒪_{X,x}` is Cohen–Macaulay (`cm`) of dimension `n - dim closure x`, and the ideal
`⟨s'⟩_x` has height `dim 𝒪_{X,x} - dim 𝒪_{Zs,x} = c` (`Zs` integral of dimension `2 = n - c`, finite type
over `k`), so `s'` is a regular sequence in `𝒪_{X,x}` and `K(s')_x` is acyclic; at `x ∉ Zs` some `s'_j`
is a unit and `K(s')_x` is acyclic (it is a cone).  Tensor with the flat `A^m` (invertible). -/
theorem koszul_filtration (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (c : ℕ) (hc : c + 2 = n) (m' : Fin c → ℕ)
    (xs : Finset (CodimOne X)) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))
    (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
    [IsClosedImmersion ι] (hι : CIWit f ι A m' s' xs) :
    ∃ Z : ℕ → X.Modules, IsZero (Z (c + 1)) ∧
      Nonempty (Z 1 ≅ Stacks.ClosedImmersion.idealSheaf ι.toLRSHom.toShHom) ∧
      ∀ p : ℕ, 1 ≤ p → p ≤ c → ∀ m : ℕ, ∑ j, m' j ≤ m →
        ∃ S : ShortComplex X.Modules, S.ShortExact ∧
          Nonempty (S.X₁ ≅ twT X A (Z (p + 1)) m) ∧
          Nonempty (S.X₃ ≅ twT X A (Z p) m) ∧
          Nonempty (S.X₂ ≅ ⨁ fun J : {J : Finset (Fin c) // J.card = p} =>
            twT X A (SheafOfModules.unit X.ringCatSheaf) (m - ∑ j ∈ J.1, m' j)) :=
  koszul_filtration_aux hX n hn A c hc m' xs s' Zs ι hι

end KLOS.Lsim.Dense

end
