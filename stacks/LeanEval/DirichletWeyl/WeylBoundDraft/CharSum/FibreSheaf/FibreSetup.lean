module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Lisse
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Rep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Fibre
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreCohomology
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreDim
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Frobenius
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.ProductRep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Prime

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Setup for the assembly of the lisse rank-two sheaf (leaf `L1.A4`): the total family `X'_full`

This file lives downstream of the leaves `A1` (`Lisse`), `A2` (`Rep`), `A2'` (`Fibre`),
`A3` (`FibreCohomology`, `FibreDim`), which is why `exists_traceRep` is not in `FibreSheaf.lean`
(those leaves import it).

**Hypothesis `hdiv : p - 1 ∣ ℓ - 1`.**  Without a relation between `ℓ` and `p` the statement is
false (e.g. `p = 7`, `χ` cubic, `ℓ = 2`: `I(3) ∈ ℚ(√-3) ∖ ℚ` but `-3` is not a square in `ℚ₂`, while
every
`Tr ρ(Frob)` lies in `ℚ_2`).  With `hdiv`, `μ_{p-1} ⊂ ℚ_ℓ` so that the Kummer character lifts
(cf. `exists_kummerRep`).  Downstream must choose `ℓ ≡ 1 mod (p - 1)` (Dirichlet).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology AlgebraicGeometry.SmallEtale
  Stacks.Frobenius

namespace DirichletWeylBound.CharSum

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

section Setup

variable (p : ℕ) [Fact p.Prime]

/-- `X'_full = {(r, w) : w (w-1) (r w - 1) ≠ 0} ⊆ 𝔸²` over `𝔸¹ = Spec 𝔽_p[r]`. -/
abbrev fullFam : Scheme := Spec (.of (famRing (Polynomial.X : (ZMod p)[X])))

/-- The coordinate ring of `X'_full`. -/
abbrev fullRing : Type := famRing (Polynomial.X : (ZMod p)[X])

/-- The projection `X'_full ⟶ 𝔸¹`. -/
abbrev fullHom : fullFam p ⟶ Spec (.of (ZMod p)[X]) := famStructure _ _

/-- The big étale site containing `X'_full` and `𝔸¹`; it contains all `U_g` and `X'_g`. -/
abbrev fullSite : BigEtaleSite.{0} := BigEtaleSite.ofSet {fullFam p, Spec (.of (ZMod p)[X])}

/-- `X'_full` as an object of `fullSite p`. -/
abbrev fullObj : (fullSite p).Scheme :=
  ⟨fullFam p, BigEtaleSite.contains_ofSet _ (by simp)⟩

/-- `𝔸¹` as an object of `fullSite p`. -/
abbrev affObj : (fullSite p).Scheme :=
  ⟨Spec (.of (ZMod p)[X]), BigEtaleSite.contains_ofSet _ (by simp)⟩

/-- `fullHom` as a morphism of `fullSite p`. -/
abbrev fullMor : fullObj p ⟶ affObj p := ⟨fullHom p⟩

variable {p}

instance : LocallyOfFiniteType (fullHom p) := inferInstance
instance : IsNoetherian (fullFam p) := by infer_instance

instance : LocallyOfFiniteType ((fullSite p).inclusion.map (fullMor p)) :=
  inferInstanceAs (LocallyOfFiniteType (fullHom p))
instance : QuasiCompact ((fullSite p).inclusion.map (fullMor p)) :=
  inferInstanceAs (QuasiCompact (fullHom p))
instance : IsSeparated ((fullSite p).inclusion.map (fullMor p)) :=
  inferInstanceAs (IsSeparated (fullHom p))

theorem fibrePoly_ne_zero_of_nontrivial {R : Type*} [CommRing R] [IsDomain R] (a : R)
    :
    fibrePoly a ≠ 0 := by
  have h1 : (Polynomial.X - 1 : R[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero (1 : R)
  refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero h1) ?_
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

instance isDomain_fullRing : IsDomain (fullRing p) :=
  IsLocalization.isDomain_localization (R := (ZMod p)[X][X])
    (M := Submonoid.powers (fibrePoly (Polynomial.X : (ZMod p)[X])))
    (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero (fibrePoly_ne_zero_of_nontrivial _)))

instance : ConnectedSpace (fullFam p) := inferInstance

variable (g : (ZMod p)[X]) [Fact (g ≠ 0)]

omit [Fact (g ≠ 0)] in
theorem lineScheme_contains : (fullSite p).Contains (lineScheme p g) :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
    (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X] (lineRing p g)))) (affObj p).property

/-- `U_g` as an object of `fullSite p`. -/
abbrev lineObj' : (fullSite p).Scheme := ⟨lineScheme p g, lineScheme_contains g⟩

omit [Fact (g ≠ 0)] in
theorem famScheme_contains' : (fullSite p).Contains (famScheme g) :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (famHom g) (lineObj' g).property

/-- `X'_g` as an object of `fullSite p`. -/
abbrev famObj' : (fullSite p).Scheme := ⟨famScheme g, famScheme_contains' g⟩

/-- `U_g ⟶ 𝔸¹`. -/
abbrev lineMor : lineObj' g ⟶ affObj p :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap (ZMod p)[X] (lineRing p g)))⟩

/-- `π : X'_g ⟶ U_g`. -/
abbrev famMor : famObj' g ⟶ lineObj' g := ⟨famHom g⟩

/-- `X'_g ⟶ X'_full`. -/
abbrev incMor : famObj' g ⟶ fullObj p :=
  ⟨Spec.map (CommRingCat.ofHom (famMap (algebraMap (ZMod p)[X] (lineRing p g)) Polynomial.X))⟩

end Setup

section Leaves

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The structure morphism `X'_full ⟶ Spec 𝔽_p`. -/
abbrev fullStr (p : ℕ) [Fact p.Prime] : fullFam p ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (fullRing p)))

/-- The coordinate `w` of `X'_full`. -/
def fullW : fullRing p := algebraMap (ZMod p)[X][X] (fullRing p) Polynomial.X

/-- The coordinate `r` of `X'_full`. -/
def fullR : fullRing p :=
  algebraMap (ZMod p)[X][X] (fullRing p) (Polynomial.C (Polynomial.X : (ZMod p)[X]))

theorem isUnit_algebraMap_of_fibrePoly_eq' {R : Type*} [CommRing R] (a : R) {q r : R[X]}
    (h : fibrePoly a = q * r) : IsUnit (algebraMap R[X] (famRing a) q) := by
  have hu : IsUnit (algebraMap R[X] (famRing a) (fibrePoly a)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hu' : IsUnit (algebraMap R[X] (famRing a) q * algebraMap R[X] (famRing a) r) := by
    rw [← map_mul, ← h]; exact hu
  exact isUnit_of_mul_isUnit_left hu'

/-- The unit `w` of `X'_full`. -/
def fullUnitW : (fullRing p)ˣ :=
  (isUnit_algebraMap_of_fibrePoly_eq' (Polynomial.X : (ZMod p)[X]) (q := Polynomial.X)
    (r := (Polynomial.X - 1) * (Polynomial.C (Polynomial.X : (ZMod p)[X]) * Polynomial.X - 1))
    (by simp only [fibrePoly]; ring)).unit

/-- The unit `w - 1` of `X'_full`. -/
def fullUnitW1 : (fullRing p)ˣ :=
  (isUnit_algebraMap_of_fibrePoly_eq' (Polynomial.X : (ZMod p)[X]) (q := Polynomial.X - 1)
    (r := Polynomial.X * (Polynomial.C (Polynomial.X : (ZMod p)[X]) * Polynomial.X - 1))
    (by simp only [fibrePoly]; ring)).unit

/-- The unit `r w - 1` of `X'_full`. -/
def fullUnitRW : (fullRing p)ˣ :=
  (isUnit_algebraMap_of_fibrePoly_eq' (Polynomial.X : (ZMod p)[X])
    (q := Polynomial.C (Polynomial.X : (ZMod p)[X]) * Polynomial.X - 1)
    (r := Polynomial.X * (Polynomial.X - 1))
    (by simp only [fibrePoly]; ring)).unit

theorem coe_fullUnitW : ((fullUnitW (p := p) : (fullRing p)ˣ) : fullRing p) = fullW := rfl

theorem coe_fullUnitW1 : ((fullUnitW1 (p := p) : (fullRing p)ˣ) : fullRing p) = fullW - 1 := by
  simp [fullUnitW1, fullW]

theorem coe_fullUnitRW : ((fullUnitRW (p := p) : (fullRing p)ˣ) : fullRing p) = fullR * fullW -
    1 := by
  change algebraMap (ZMod p)[X][X] (fullRing p) (Polynomial.C (Polynomial.X : (ZMod p)[X]) *
      Polynomial.X - 1) = _
  rw [map_sub, map_mul, map_one]
  rfl

end Leaves

section Conn

variable {p : ℕ} [Fact p.Prime] (g : (ZMod p)[X]) [Fact (g ≠ 0)]

theorem isDomain_famRing_of_isDomain {R : Type*} [CommRing R] [IsDomain R] (a : R) :
    IsDomain (famRing a) :=
  IsLocalization.isDomain_localization (R := R[X])
    (M := Submonoid.powers (fibrePoly a))
    (Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero (fibrePoly_ne_zero_of_nontrivial _)))

theorem connectedSpace_spec_of_isDomain (S : Type) [CommRing S] [IsDomain S] :
    ConnectedSpace (Spec (.of S)) := inferInstance

theorem connectedSpace_spec_famRing {R : Type} [CommRing R] [IsDomain R] (a : R) :
    ConnectedSpace (Spec (.of (famRing a))) := by
  have := isDomain_famRing_of_isDomain a
  exact connectedSpace_spec_of_isDomain (famRing a)

/-- The fibre of `X'_g → U_g` over a point is connected and nonempty (it is `Spec` of a domain). -/
instance fibre_connected_nonempty (y : PrimeSpectrum (lineRing p g)) :
    ConnectedSpace (((fullSite p).inclusion.map (famMor g)).fiber y) := by
  let i := Arrow.leftFunc.mapIso (famFibreIso (g := g) y)
  have h : ConnectedSpace (Spec (.of (famRing
      (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g))))) :=
    connectedSpace_spec_famRing _
  have h' : ConnectedSpace ↥(Arrow.leftFunc.obj (Arrow.mk (Spec.map (CommRingCat.ofHom
      (algebraMap y.asIdeal.ResidueField (famRing
        (algebraMap (lineRing p g) y.asIdeal.ResidueField (lineParam g)))))))) := h
  exact Function.Surjective.connectedSpace (f := i.inv.base) (Scheme.Hom.surjective i.inv)
    (Scheme.Hom.continuous _)

instance connectedSpace_famScheme : ConnectedSpace (famScheme g) :=
  connectedSpace_spec_famRing (R := lineRing p g) (lineParam g)

instance : ConnectedSpace ((fullSite p).inclusion.obj (fullObj p)) :=
  inferInstanceAs (ConnectedSpace (fullFam p))

instance : IsNoetherian ((fullSite p).inclusion.obj (fullObj p)) :=
  inferInstanceAs (IsNoetherian (fullFam p))

instance : ConnectedSpace ((fullSite p).inclusion.obj (famObj' g)) :=
  inferInstanceAs (ConnectedSpace (famScheme g))

instance connectedSpace_fibre_inclusion (y : (lineObj' g).1) :
    ConnectedSpace (((fullSite p).inclusion.map (famMor g)).fiber y) :=
  fibre_connected_nonempty g y

end Conn

end DirichletWeylBound.CharSum
