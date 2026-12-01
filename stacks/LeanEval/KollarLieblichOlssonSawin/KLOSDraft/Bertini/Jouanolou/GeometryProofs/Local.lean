module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Ratio
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier

set_option maxSynthPendingDepth 3

/-!
# Local equations of the zero locus of a section

For a section `σ` of an invertible module `L` on `X`, near every point `c` there is an affine open
`W ∋ c` and `a ∈ Γ(X, W)` with `Z(σ) ∩ W = V(a)`: the zero locus is locally cut out by a single
function.

## Main results
* `KLOS.Bertini.Jouanolou.Local.exists_affineOpen_zeroLocus_eq` : local principal description
  of `Z(σ)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Jouanolou.Local

variable {X : Scheme.{u}} {L : X.Modules} [IsInvertibleModule X L]

/-- Locally `Z(σ) = V(a)`: near any point there is an affine open `W` and `a ∈ Γ(X, W)` with
`Z(σ) ∩ W = W ∖ D(a)`. -/
theorem exists_affineOpen_zeroLocus_eq (σ : Γ(L, ⊤)) (c : X) :
    ∃ (W : X.Opens) (_ : IsAffineOpen W) (_ : c ∈ W) (a : Γ(X, W)),
      ∀ y (hy : y ∈ W), y ∈ zeroLocus L σ ↔ y ∉ X.basicOpen a := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹IsInvertibleModule X L›
  obtain ⟨U, hcU⟩ := Stacks.Divisors.exists_affineOpens_mem c
  obtain ⟨g, hcg, hle, ⟨e⟩⟩ := exists_basicOpen_linearEquiv L U c hcU
  refine ⟨X.basicOpen g, U.2.basicOpen g, hcg, e (L.presheaf.map (homOfLE le_top).op σ), ?_⟩
  intro y hy
  unfold zeroLocus
  rw [zeroSchemeOfSection_eq_zeroScheme]
  show y ∈ (Stacks.Divisors.zeroScheme X L σ).supportSet ↔ _
  rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem
      (U := ⟨X.basicOpen g, U.2.basicOpen g⟩) hy,
    zeroScheme_ideal_of_trivialization X L σ ⟨X.basicOpen g, U.2.basicOpen g⟩ e _ rfl,
    Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
  simp

end KLOS.Bertini.Jouanolou.Local
end
