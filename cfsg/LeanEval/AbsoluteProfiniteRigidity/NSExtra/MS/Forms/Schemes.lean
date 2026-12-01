module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Basic

/-!
# Forms families: the five natural schemes

`BLUEPRINT-MSForms.md` §2.  For a classical group `Ŝ` with `FormFamilyData`, every
characteristically simple `1 < L < S = StatedProj Ŝ` falls into one of five cases according to
the `Ŝ`-module structure of `V = K^ι` restricted to `Ĺ = liftS Ŝ L`:
1. `V|Ĺ` not semisimple: `Y = Stab(soc ∩ soc^⊥)` (a nonzero totally isotropic subspace);
2a. semisimple, the centre `Z` of the commutant has a nontrivial idempotent: `Y = N(Z)`
   (isotypic decomposition);
2b. semisimple, `Z` a field `≠ K`: `Y = N(Z)` (extension field structure);
2c. semisimple, `Z = K`, commutant `C ≠ K`: `Y = N(C)` (tensor decomposition);
3. scalar commutant (absolutely irreducible): `Y = N(Ĺ)`.
Each scheme lemma takes the corresponding orbit count (a statement about the form, proved per
family in `Forms/Orbits*.lean`) as a hypothesis.

**References.** Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984); Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, Ch. 4; the scheme count is the Mann–Shalev step of Nikolov–Segal, *On finitely generated profinite groups, I*, Ann. Math. 165 (2007) (arXiv 1102.3037), §§ on the class bound.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- `W` is an `H`-irreducible subspace: nonzero, invariant, with no invariant subspaces strictly
between `⊥` and `W`. -/
def IsIrredSub (H : Subgroup (GL ι K)) (W : Submodule K (ι → K)) : Prop :=
  W ≠ ⊥ ∧ IsInvSub H W ∧ ∀ W' ≤ W, IsInvSub H W' → W' = ⊥ ∨ W' = W

/-- The socle of `V` as an `H`-module. -/
def soc (H : Subgroup (GL ι K)) : Submodule K (ι → K) :=
  sSup {W | IsIrredSub H W}

/-- The radical `soc ∩ soc^⊥` of the socle. -/
def radSoc {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (H : Subgroup (GL ι K)) :
    Submodule K (ι → K) :=
  soc H ⊓ perp B (soc H)

/-- A subalgebra has an idempotent other than `0` and `1`. -/
def HasNontrivIdem (C : Subalgebra K (Matrix ι ι K)) : Prop :=
  ∃ e ∈ C, e * e = e ∧ e ≠ 0 ∧ e ≠ 1

/-- A subalgebra consists of scalars. -/
def IsScalarAlg (C : Subalgebra K (Matrix ι ι K)) : Prop :=
  ∀ X ∈ C, ∃ c : K, X = c • 1

/-- `𝒞` lies in at most `b` orbits of `G` acting on subalgebras by conjugation. -/
def AlgOrbitBound (G : Subgroup (GL ι K)) (𝒞 : Set (Subalgebra K (Matrix ι ι K))) (b : ℕ) : Prop :=
  ∃ R : Set (Subalgebra K (Matrix ι ι K)), Nat.card R ≤ b ∧ ∀ C ∈ 𝒞, ∃ r ∈ R, ∃ g ∈ G,
    (C : Set (Matrix ι ι K)) = (fun X => (g : Matrix ι ι K) * X * (g⁻¹ : GL ι K)) '' r

/-! ### The case sets (in `StatedProj Ŝ`) and the orbit sets (in `GL ι K`) -/

/-- Case 1. -/
def D1 (Ŝ : Subgroup (GL ι K)) : Set (Subgroup (StatedProj Ŝ)) :=
  {L | ¬ IsSemisimpleRep (liftS Ŝ L)}

/-- Case 2a. -/
def D2a (Ŝ : Subgroup (GL ι K)) : Set (Subgroup (StatedProj Ŝ)) :=
  {L | IsSemisimpleRep (liftS Ŝ L) ∧ HasNontrivIdem (commCenter (liftS Ŝ L))}

/-- Case 2b. -/
def D2b (Ŝ : Subgroup (GL ι K)) : Set (Subgroup (StatedProj Ŝ)) :=
  {L | IsSemisimpleRep (liftS Ŝ L) ∧ ¬ HasNontrivIdem (commCenter (liftS Ŝ L)) ∧
    ¬ IsScalarAlg (commCenter (liftS Ŝ L))}

/-- Case 2c. -/
def D2c (Ŝ : Subgroup (GL ι K)) : Set (Subgroup (StatedProj Ŝ)) :=
  {L | IsSemisimpleRep (liftS Ŝ L) ∧ IsScalarAlg (commCenter (liftS Ŝ L)) ∧
    ¬ IsScalarCommutant (liftS Ŝ L)}

/-- Case 3. -/
def D3 (Ŝ : Subgroup (GL ι K)) : Set (Subgroup (StatedProj Ŝ)) :=
  {L | IsCharSimpleSub L ∧ L ≠ ⊤ ∧ IsSemisimpleRep (liftS Ŝ L) ∧ IsScalarCommutant (liftS Ŝ L)}

/-- Orbit set for case 1: nonzero totally isotropic subspaces. -/
def totIsoSubs {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) : Set (Submodule K (ι → K)) :=
  {W | W ≠ ⊥ ∧ IsTotIso B W}

/-- Orbit set for case 2a: centres of commutants of semisimple subgroups of `P` with a
nontrivial idempotent. -/
def ctr2a (P : Subgroup (GL ι K)) : Set (Subalgebra K (Matrix ι ι K)) :=
  {C | ∃ H ≤ P, IsSemisimpleRep H ∧ HasNontrivIdem (commCenter H) ∧ C = commCenter H}

/-- Orbit set for case 2b: centres of commutants that are non-scalar and have no nontrivial
idempotent (fields). -/
def ctr2b (P : Subgroup (GL ι K)) : Set (Subalgebra K (Matrix ι ι K)) :=
  {C | ∃ H ≤ P, IsSemisimpleRep H ∧ ¬ HasNontrivIdem (commCenter H) ∧
    ¬ IsScalarAlg (commCenter H) ∧ C = commCenter H}

/-- Orbit set for case 2c: non-scalar commutants with scalar centre (central simple). -/
def comm2c (P : Subgroup (GL ι K)) : Set (Subalgebra K (Matrix ι ι K)) :=
  {C | ∃ H ≤ P, IsSemisimpleRep H ∧ IsScalarAlg (commCenter H) ∧ ¬ IsScalarCommutant H ∧
    C = commutant H}

/-- Orbit set for case 3: the preimages of the subgroups in case 3. -/
def abs3 (Ŝ : Subgroup (GL ι K)) : Set (Subgroup (GL ι K)) :=
  liftS Ŝ '' D3 Ŝ

/-! ### Extra hypotheses on `Ŝ` used for properness in cases 2a–2c -/

/-- `S = StatedProj Ŝ` is non-abelian simple, has no proper subgroup of index `≤ |ι|`, and has
order `> |K|^(2|ι|)`. -/
structure LargeSimple (Ŝ : Subgroup (GL ι K)) [Fintype K] : Prop where
  simple : IsSimpleGroup (StatedProj Ŝ)
  nonabelian : ¬ IsMulCommutative (StatedProj Ŝ)
  minIndex_gt : ∀ H : Subgroup (StatedProj Ŝ), H ≠ ⊤ → Fintype.card ι < H.index
  card_gt : Fintype.card K ^ (2 * Fintype.card ι) < Nat.card (StatedProj Ŝ)

end NikolovSegal.MS.Forms
