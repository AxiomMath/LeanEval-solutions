module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Descent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ImageDimAmple.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Poly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Transfer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.SpreadOutMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Reduction

set_option maxSynthPendingDepth 3

/-!
# Bertini irreducibility (book 10.1.8, 10.1.13–10.1.15)

* `irreducible_of_irreducible_component_inter` (10.1.8(3), Galois descent): proved in `Descent.lean`.
* `bertini_irreducible_finite_P2` (10.1.13, Jouanolou): finite cover of `ℙ²`, `k` algebraically closed.
* `bertini_irreducible_algClosed` (10.1.14): `k` algebraically closed, mobile system whose image
  has dimension `≥ 2`.
* `bertini_irreducible` (10.1.15, **key**): `k` of characteristic `0` (infinite fields suffice
  in the book), `X` integral (not necessarily geometrically irreducible!).
* `bertini_irreducible_of_ample`: the case used most often (`L` ample, `V` base point free,
  `dim X ≥ 2`).

"Dense open subset `U` of `|V|` with `H_λ` irreducible for `λ ∈ U(k)`" is formalised by
`IsGeneral` (`Bertini/Defs.lean`); over an infinite field such `U` has `k`-points
(`IsGeneral.exists`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

/-- The map attached to an ample base point free system is finite, so its image has dimension
`dim X`: `ImageDimGE r V` if `L` is ample, `V` has no base points and `dim X ≥ r`. -/
theorem imageDimGE_of_ample [CharZero k] [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (r : ℕ) (hdim : (r : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ImageDimGE r V :=
  ImageDimAmple.imageDimGE_of_ample' hL V hV r hdim

/-- **Book 10.1.13** (Jouanolou 6.10.3): `X` an irreducible surface, finite over `ℙ²` by the net
`V` (here: `L` ample, `V ⊆ Γ(L)` of dimension `3` without base points, so `φ_V : X → ℙ²` is
finite), `k` algebraically closed. For a general line `ℓ`, `φ_V⁻¹(ℓ) = Z(s)` is irreducible. -/
theorem bertini_irreducible_finite_P2 [IsAlgClosed k] [CharZero k] [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (hrank : Module.finrank k V = 3)
    (hdim : topologicalKrullDim X = 2) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (locus s)) :=
  KLOS.Bertini.Jouanolou.isGeneral_irreducible_locus hL V hV hrank hdim
    (imageDimGE_of_ample f hL V hV 2 (by rw [hdim]; norm_num))

/-- **Book 10.1.14** (Bertini irreducibility I): `k` algebraically closed, `X` an integral proper
`k`-variety, `V` a mobile linear system whose map `X ⇢ |V|^∨` has image of dimension `≥ 2`.
Then the general member is irreducible. -/
theorem bertini_irreducible_algClosed [IsAlgClosed k] [CharZero k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V] (hV : IsMobile V) (hdim : ImageDimGE 2 V) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (locus s)) :=
  isGeneral_irreducible_of_dense f V (fun G hG => exists_irreducible_member f V hV hdim G hG)

/-- **Book 10.1.15** (Bertini irreducibility II; key theorem, used in ch. 8): `k` of
characteristic `0`, `X` an integral proper `k`-variety (irreducible, *not* necessarily
geometrically irreducible), `V` a mobile finite-dimensional linear system with image of
dimension `≥ 2`. Then there is a nonzero polynomial function `F` on `V` such that `Z(s)` is
irreducible whenever `F(s) ≠ 0` (a dense open of `|V|`, with `k`-points as `k` is infinite).
Book proof: reduce to 10.1.14 over `K = k̄` on the irreducible components of `X_K`, take the norm
of the polynomials over `Gal(K/k)`, and descend with 10.1.8(3). -/
theorem bertini_irreducible [CharZero k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V] (hV : IsMobile V) (hdim : ImageDimGE 2 V) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (locus s)) := by
  classical
  let K := AlgebraicClosure k
  haveI : IsAlgClosure k K := inferInstance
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
  obtain ⟨Y, g, hY, hg, ι, hι, L', hL', W, hW, c, hrange, hmob, hdimW, hadd, hsmul, hspan,
    hlocus⟩ := exists_component_model f V hV hdim K _ hC
  obtain ⟨FW, hFW0, hFW⟩ := bertini_irreducible_algClosed g W hmob hdimW
  obtain ⟨F, hF0, hF⟩ := exists_poly_of_semilinear_span c hadd hsmul hspan FW hFW0
  refine ⟨F, hF0, fun s hs => ?_⟩
  have hirr : IsIrreducible (locus (c s)) := hFW (c s) (hF s hs)
  have hZ : IsClosed (locus s) := (zeroSchemeOfSection X L (sec s)).support.isClosed
  refine irreducible_of_irreducible_component_inter f K (locus s) hZ _ hC ?_
  have key : irreducibleComponent y ∩ baseChangeProj f K ⁻¹' locus s = ι.base '' locus (c s) :=
    (hlocus s).symm
  rw [key]
  exact hirr.image _ ι.base.hom.continuous.continuousOn

/-- A base point free system has no fixed component. -/
theorem IsBaseFree.isMobile {V : LinSys f L} (hV : IsBaseFree V) : IsMobile V :=
  fun y => by
    obtain ⟨s, hs, hy⟩ := hV y.1
    exact ⟨s, hs, hy⟩

/-- Bertini irreducibility for ample base point free systems on varieties of dimension `≥ 2`. -/
theorem bertini_irreducible_of_ample [CharZero k] [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (locus s)) :=
  bertini_irreducible f V hV.isMobile (imageDimGE_of_ample f hL V hV 2 hdim)

end KLOS.Bertini

end
