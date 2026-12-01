module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulE
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Restrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulRing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDimA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDimB

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf D: regularity at the points of `Zs`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits ZeroObject
open AlgebraicGeometry.Scheme.Modules

universe u

namespace KLOS.Lsim.Dense

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
  {c : ℕ} (m' : Fin c → ℕ) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))

variable {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
  [IsClosedImmersion ι]

/-- **Leaf Dim (dimension count along `Zs`).**  For `z : Zs` and an affine open `W ∋ ι z`, the
local ring `𝒪_{X,ι z}` modulo the stalk of `ker ι^♯` (that is, `𝒪_{Zs,z}`, as `ι` is a closed
immersion) has dimension `dim 𝒪_{X,ι z} - c`.  Proof (TRUE; not formalized): `X` and `Zs` are
integral and of finite type over `k` (`NPVar`, `GoodSurf.npvar`; projective), so
`dim 𝒪_{X,x} = dim X - dim closure{x}` (here `dim X = n = c + 2`) and
`dim 𝒪_{Zs,z} = dim Zs - dim closure{z} = 2 - dim closure{z}` (`dim2`), and `closure{ι z} = ι (closure{z})`
has the same dimension as `closure{z}` (closed immersion), so
`dim 𝒪_{X,ιz} = dim 𝒪_{Zs,z} + c`; finally `𝒪_{X,ι z} / (ker ι^♯)_x ≅ 𝒪_{Zs,z}`
(surjectivity of the stalk map of a closed immersion). -/
theorem dim_quotient_stalk (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (hc : c + 2 = n) (xs : Finset (CodimOne X)) (hι : CIWit f ι A m' s' xs) (z : Zs)
    {W : X.Opens} (hW : IsAffineOpen W) (hxW : ι z ∈ W) :
    ringKrullDim (X.presheaf.stalk (ι z) ⧸
        Ideal.map (X.presheaf.germ W (ι z) hxW).hom (RingHom.ker (ι.app W).hom)) + c =
      ringKrullDim (X.presheaf.stalk (ι z)) := by
  haveI := hX.isProper
  haveI : LocallyOfFiniteType f := inferInstance
  rw [ringKrullDim_quotient_stalk_eq ι z hW hxW]
  have h := ringKrullDim_stalk_add_of_closedImmersion f ι z n hn 2 hι.dim2
  have : n - 2 = c := by omega
  rw [this] at h
  exact h

/-- **Leaf D (regularity at the points of `Zs`).**  At `x = ι z` the local ring is
Cohen-Macaulay (`cm`), the ideal `ker ι^♯_x = (g_j)` has height `c` (`dim_quotient_stalk`), so by
`Stacks.CohenMacaulay.RegularSequence.solution` the sequence `germ g_j` is regular, hence Koszul
regular. -/
theorem kE_regular_at (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n)
    (hc : c + 2 = n) (xs : Finset (CodimOne X)) (hι : CIWit f ι A m' s' xs) (z : Zs)
    {W : X.Opens} (hW : IsAffineOpen W) (hxW : ι z ∈ W) (g : Fin c → Γ(X, W))
    (hker : RingHom.ker (ι.app W).hom = Ideal.span (Set.range g))
    (hmem : ∀ j, X.presheaf.germ W (ι z) hxW (g j) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk (ι z))) :
    Koszul.IsKoszulRegular fun j => X.presheaf.germ W (ι z) hxW (g j) := by
  have hdim := dim_quotient_stalk A m' s' ι hX n hn hc xs hι z hW hxW
  rw [hker, Ideal.map_span, ← Set.range_comp] at hdim
  exact koszulRegular_of_cm (hι.cm z) _ hmem hdim

end KLOS.Lsim.Dense

end
