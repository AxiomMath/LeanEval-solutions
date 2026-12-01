module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Rings
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Trdeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres

set_option maxSynthPendingDepth 3

/-!
# The members `S₁, S₂` of the pencil `k(h)` (book 6.5.7 (b), cluster P-lin)

If `g ∈ K(X)` is transcendental over `k`, `S = {y | ord_y g > 0}` and `T = {y | ord_y g < 0}` are
nonempty, all `ord_y g = 1` on `S`, and `tSupp S \ (tSupp S ∩ tSupp T)` is connected, then `S` is a
true member of the pencil `k(g)` (provided `k(g)` is a genuine pencil field, i.e. the black boxes
`pFibre_eq_iUnion`, `pFibre_inter_eq_pBase` of P-core apply, which they do since `trdeg = 1`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Plin

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

theorem member_of_div (hX : NPVar X k f) :
    letI := functionFieldAlgebra f
    ∀ g : X.functionField, Transcendental k g →
    ∀ S T : Set (CodimOne X), S.Nonempty → T.Nonempty →
    (∀ y : CodimOne X, y ∈ S ↔ 0 < X.ord g y.1) → (∀ y ∈ S, X.ord g y.1 = 1) →
    (∀ y : CodimOne X, y ∈ T ↔ X.ord g y.1 < 0) →
    IsConnected (tSupp S \ (tSupp S ∩ tSupp T)) →
    S ∈ algTPencil (IntermediateField.adjoin k {g}) ∧
      IsTrueMember (IntermediateField.adjoin k {g}) S := by
  letI := functionFieldAlgebra f
  intro g hg S T hSne hTne hS hS1 hT hconn
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hc := constOrd_functionFieldAlgebra f
  have hg0 : g ≠ 0 := fun h => hg ⟨Polynomial.X, Polynomial.X_ne_zero, by simp [h]⟩
  have hg' := transcendental_inv hg
  set F : PencilField f := IntermediateField.adjoin k {g} with hFdef
  have hpenc : F.IsPencil f := trdeg_adjoin_simple hg
  obtain ⟨y₀, hy₀⟩ := hSne
  obtain ⟨y₁, hy₁⟩ := hTne
  have hy₀pos := (hS y₀).1 hy₀
  have hy₁neg := (hT y₁).1 hy₁
  have hy₁pos : 0 < X.ord g⁻¹ y₁.1 := by rw [ord_inv hg0]; omega
  have hcompS : pComponents f F y₀ = S := by
    have := components_eq_of_pos hc hg y₀ hy₀pos
    ext y
    exact ((Set.ext_iff.1 this y).trans (hS y).symm)
  have hcompT : pComponents f F y₁ = T := by
    have := components_eq_of_pos hc hg' y₁ hy₁pos
    rw [adjoin_inv_eq hg] at this
    ext y
    refine (Set.ext_iff.1 this y).trans ?_
    rw [hT y, Set.mem_setOf_eq, ord_inv hg0]
    omega
  have hv₀ : pVertical f F y₀ := isVertical_of_pos hg y₀ hy₀pos
  have hv₁ : pVertical f F y₁ := by
    have := isVertical_of_pos hg' y₁ hy₁pos
    rwa [adjoin_inv_eq hg] at this
  have hne : pRing f F y₀.1 ≠ pRing f F y₁.1 := by
    intro h
    have h1 := inv_mem_pencilRing hg y₁.2 hy₁neg.le
    have h' : pencilRing (IntermediateField.adjoin k {g}) y₀.1 =
        pencilRing (IntermediateField.adjoin k {g}) y₁.1 := h
    exact inv_not_mem_pencilRing hg y₀.2 hy₀pos (by rw [h']; exact h1)
  have hfib₀ : pFibre f F y₀ = tSupp S := by
    rw [pFibre_eq_iUnion hX F hpenc hv₀, hcompS]; rfl
  have hfib₁ : pFibre f F y₁ = tSupp T := by
    rw [pFibre_eq_iUnion hX F hpenc hv₁, hcompT]; rfl
  have hbase : pBase f F = tSupp S ∩ tSupp T := by
    rw [← pFibre_inter_eq_pBase hX F hpenc hv₀ hv₁ hne, hfib₀, hfib₁]
  have hST : ∀ y, y ∈ S → y ∉ T := fun y h1 h2 => by
    have := (hS y).1 h1; have := (hT y).1 h2; omega
  have hM : ∀ y ∈ S, y.1 ∈ tSupp S \ (tSupp S ∩ tSupp T) := fun y hy =>
    ⟨Set.mem_biUnion hy (subset_closure rfl), fun h => hST y hy (mem_of_mem_tSupp h.2)⟩
  refine ⟨⟨y₀, hv₀, ?_⟩, ⟨y₀, hv₀, isKRational_of_pos hc hg y₀ hy₀pos, ?_, ?_⟩⟩
  · ext y'
    constructor
    · intro hy'
      have hmem : y' ∈ pComponents f F y₀ := hcompS ▸ hy'
      refine ⟨hmem.1, hmem.2, ?_⟩
      change connectedComponentIn (pFibre f F y₀ \ pBase f F) y'.1 =
        connectedComponentIn (pFibre f F y₀ \ pBase f F) y₀.1
      rw [hfib₀, hbase]
      rw [hconn.isPreconnected.connectedComponentIn (hM y' hy'),
        hconn.isPreconnected.connectedComponentIn (hM y₀ hy₀)]
    · rintro ⟨hv, hr, -⟩
      have : y' ∈ pComponents f F y₀ := ⟨hv, hr⟩
      rwa [hcompS] at this
  · rw [← hcompS]; rfl
  · intro y' hy'
    exact ⟨g, IntermediateField.mem_adjoin_simple_self k g, hg0, hS1 y' hy'⟩

end KLOS.Plin

end
