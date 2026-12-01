module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Rep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Fibre
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Torsor
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.FibreKummerGeometric
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyCoinvariants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCompactSupportZero
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Leaf L1.A3a: `H⁰_c = H²_c = 0` for a rank-one representation sheaf on a curve

* `subsingleton_H0_of_isAffine`: `H⁰_c(U_k̄, ℱ_τ) = 0` on a smooth connected affine curve
(`LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_zero_representationSheaf`).
* `subsingleton_coinvariants_rank_one`: coinvariants of a rank-one representation vanish as soon as
  some element of the subgroup acts non-trivially.
* `subsingleton_H2_of_geometric_nontrivial`: `H²_c(U_k̄, ℱ_τ) = 0` for a smooth geometrically
  connected curve over a finite field and a rank-one `τ` which is non-trivial on the geometric
  fundamental group (`Stacks.EtaleCohomology.curveCoinvariantsInput`).

The fibre-specific input (non-triviality of the Kummer character on the geometric `π₁` of
`𝔸¹ ∖ {0, 1, 1/r}`) is a separate hypothesis `h`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology

universe u

namespace DirichletWeylBound.CharSum

section Linear

/-- Coinvariants of a rank-one representation vanish when some `g ∈ H` acts by a scalar `≠ 1`. -/
theorem subsingleton_coinvariants_rank_one {Γ : Type*} [Group Γ] (K : Type*) [Field K]
    (τ : Γ →* GL (Fin 1) K) (H : Subgroup Γ) (g : Γ) (hg : g ∈ H) (hne : τ g ≠ 1) :
    Subsingleton (Representation.Coinvariants
      ((matrixRepresentation τ).comp H.subtype)) := by
  classical
  -- `τ g` is the scalar `a`
  set a : K := (τ g : Matrix (Fin 1) (Fin 1) K) 0 0 with ha
  have hmul : ∀ v : Fin 1 → K, matrixRepresentation τ g v = a • v := by
    intro v
    ext i
    rw [matrixRepresentation_apply, Fin.fin_one_eq_zero i]
    simp [Matrix.mulVec, dotProduct, ha, mul_comm]
  have ha1 : a ≠ 1 := by
    intro h
    apply hne
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simpa [ha] using h
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with | _ v => ?_
  induction y using Submodule.Quotient.induction_on with | _ w => ?_
  have key : ∀ v : Fin 1 → K, (Submodule.Quotient.mk v :
      Representation.Coinvariants ((matrixRepresentation τ).comp H.subtype)) = 0 := by
    intro v
    have hmem : (((matrixRepresentation τ).comp H.subtype) ⟨g, hg⟩ v - v) ∈
        Representation.Coinvariants.ker ((matrixRepresentation τ).comp H.subtype) :=
      Submodule.subset_span ⟨(⟨g, hg⟩, v), rfl⟩
    have h1 : (((matrixRepresentation τ).comp H.subtype) ⟨g, hg⟩ v - v) = (a - 1) • v := by
      simp [hmul, sub_smul]
    rw [h1] at hmem
    have := Submodule.smul_mem _ (a - 1)⁻¹ hmem
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 ha1), one_smul] at this
    exact (Submodule.Quotient.mk_eq_zero _).2 this
  rw [key v, key w]

end Linear

section Sheaf

attribute [local instance] HasDerivedCategory.standard

variable {B : BigEtaleSite.{u}} (U : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B U.1 U.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian U.1] [ConnectedSpace U.1]
  {k : Type u} [Field k] [Fintype k] (f : U.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  [IsAlgClosure k kbar]

/-- **`H⁰_c(U_k̄, ℱ_τ) = 0`** for a smooth connected affine curve `U` over a finite field and any
continuous `τ : π₁(U, x) → GL_r(ℚ_ℓ)`; in particular for the Kummer sheaf on a fibre. -/
theorem subsingleton_H0_of_isAffine [IsAffine U.1] (x : GeometricPoint U.1) {r : ℕ}
    (τ : EtaleFundamentalGroup U.1 x →* GL (Fin r) ℚ_[ℓ]) (hτ : Continuous τ) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
      (LAdicSheaf.representationSheaf B U x τ hτ) 0) :=
  LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_zero_representationSheaf
    B U ℓ f j kbar x τ hτ

variable [ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]

/-- **`H²_c(U_k̄, ℱ_τ) = 0`** for a smooth geometrically connected curve `U` over a finite field
`k` and a rank-one `τ : π₁(U, x) → GL₁(ℚ_ℓ)` which is non-trivial on the geometric fundamental
group `ker (π₁(U) → π₁(Spec k))` (`H²_c` is the geometric coinvariants of `τ`,
`curveCoinvariantsInput`; they vanish for a non-trivial character, `ℓ ≠ p`). -/
theorem subsingleton_H2_of_geometric_nontrivial (p n : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ n) (hℓ : ℓ ≠ p) (x : GeometricPoint U.1)
    (τ : EtaleFundamentalGroup U.1 x →* GL (Fin 1) ℚ_[ℓ]) (hτ : Continuous τ)
    (g : EtaleFundamentalGroup U.1 x) (hg : etaleFundamentalGroupMap f x g = 1) (hne : τ g ≠ 1) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
      (LAdicSheaf.representationSheaf B U x τ hτ) 2) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have hs : Function.Surjective (etaleFundamentalGroupMap f x) :=
    surjective_etaleFundamentalGroupMap_isAlgClosed k kbar f x
  obtain ⟨φ, hφ⟩ := hs (finiteFieldFrobenius p n hcard (x.map f))⁻¹
  obtain ⟨e, -⟩ := curveCoinvariantsInput B U ℓ k f j kbar p n hcard hℓ x τ hτ φ hφ
  have := subsingleton_coinvariants_rank_one ℚ_[ℓ] τ
    (etaleFundamentalGroupMap f x).toMonoidHom.ker g (MonoidHom.mem_ker.2 hg) hne
  exact e.injective.subsingleton

/-- **`H⁰_c = H²_c = 0` for the pullback of a rank-one representation along a morphism** `h : U → W`
(the fibre `U` of the family mapping into `W = X'`): the sheaf is `ℱ_{τ ∘ h_*}`, and the
fibre-specific
input is the element `g` of the geometric `π₁(U)` with `τ (h_* g) ≠ 1`. -/
theorem subsingleton_H0_H2_of_pullback [IsAffine U.1] (p n : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ n) (hℓ : ℓ ≠ p) (x : GeometricPoint U.1)
    {W : Scheme.{u}} [ConnectedSpace W] (h : U.1 ⟶ W)
    (τ : EtaleFundamentalGroup W (x.map h) →* GL (Fin 1) ℚ_[ℓ]) (hτ : Continuous τ)
    (g : EtaleFundamentalGroup U.1 x) (hg : etaleFundamentalGroupMap f x g = 1)
    (hne : τ (etaleFundamentalGroupMap h x g) ≠ 1) :
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
      (LAdicSheaf.representationSheaf B U x
        (τ.comp (etaleFundamentalGroupMap h x).toMonoidHom)
        (hτ.comp (etaleFundamentalGroupMap h x).continuous)) 0) ∧
    Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U ℓ f j kbar
      (LAdicSheaf.representationSheaf B U x
        (τ.comp (etaleFundamentalGroupMap h x).toMonoidHom)
        (hτ.comp (etaleFundamentalGroupMap h x).continuous)) 2) :=
  ⟨subsingleton_H0_of_isAffine U ℓ f j kbar x _ _,
    subsingleton_H2_of_geometric_nontrivial U ℓ f j kbar p n hcard hℓ x _ _ g hg hne⟩

end Sheaf

section FibreKummer

open Polynomial

variable {κ : Type} [Field κ] (b : κ)

theorem isUnit_algebraMap_of_fibrePoly_eq {q r : κ[X]} (h : fibrePoly b = q * r) :
    IsUnit (algebraMap κ[X] (famRing b) q) := by
  have hu : IsUnit (algebraMap κ[X] (famRing b) (fibrePoly b)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hu' : IsUnit (algebraMap κ[X] (famRing b) q * algebraMap κ[X] (famRing b) r) := by
    rw [← map_mul, ← h]; exact hu
  exact isUnit_of_mul_isUnit_left hu'

/-- The three units `w`, `w - 1`, `b w - 1` of the fibre ring `κ[w][1/(w(w-1)(bw-1))]`. -/
def fibreUnit : Fin 3 → (famRing b)ˣ
  | 0 => (isUnit_algebraMap_of_fibrePoly_eq b (q := Polynomial.X)
      (r := (Polynomial.X - 1) * (C b * Polynomial.X - 1))
      (by simp only [fibrePoly]; ring)).unit
  | 1 => (isUnit_algebraMap_of_fibrePoly_eq b (q := Polynomial.X - 1)
      (r := Polynomial.X * (C b * Polynomial.X - 1))
      (by simp only [fibrePoly]; ring)).unit
  | 2 => (isUnit_algebraMap_of_fibrePoly_eq b (q := C b * Polynomial.X - 1)
      (r := Polynomial.X * (Polynomial.X - 1))
      (by simp only [fibrePoly]; ring)).unit

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) (famRing b)]
  (x : GeometricPoint (Spec (.of (famRing b)))) [ConnectedSpace (Spec (.of (famRing b)))]

omit [Fact p.Prime] [ConnectedSpace (Spec (.of (famRing b)))] in
theorem fibreUnit_coe_zero : ((fibreUnit b 0 : (famRing b)ˣ) : famRing b) =
    algebraMap κ[X] (famRing b) Polynomial.X := rfl

omit [Fact p.Prime] [ConnectedSpace (Spec (.of (famRing b)))] in
theorem fibreUnit_coe_one : ((fibreUnit b 1 : (famRing b)ˣ) : famRing b) =
    algebraMap κ[X] (famRing b) (Polynomial.X - 1) := rfl

omit [Fact p.Prime] [ConnectedSpace (Spec (.of (famRing b)))] in
theorem fibreUnit_coe_two : ((fibreUnit b 2 : (famRing b)ˣ) : famRing b) =
    algebraMap κ[X] (famRing b) (C b * Polynomial.X - 1) := rfl

/-- The unit `F = w (w-1)⁻¹ (bw-1)⁻¹` of the fibre ring. -/
def fibreRatio : (famRing b)ˣ := fibreUnit b 0 * (fibreUnit b 1)⁻¹ * (fibreUnit b 2)⁻¹

omit [Fact p.Prime] [ConnectedSpace (Spec (.of (famRing b)))] in
theorem fibreRatio_base_change (Ω : Type) [Field Ω] [Algebra κ Ω] :
    famMap (algebraMap κ Ω) b (fibreRatio b : famRing b) *
        algebraMap (Polynomial Ω) (famRing (algebraMap κ Ω b))
          ((Polynomial.X - 1) * (C (algebraMap κ Ω b) * Polynomial.X - 1)) =
      algebraMap (Polynomial Ω) (famRing (algebraMap κ Ω b)) Polynomial.X := by
  have h : ((fibreRatio b : (famRing b)ˣ) : famRing b) *
      ((fibreUnit b 1 : (famRing b)ˣ) : famRing b) * ((fibreUnit b 2 : (famRing b)ˣ) : famRing b) =
      ((fibreUnit b 0 : (famRing b)ˣ) : famRing b) := by
    simp [fibreRatio, mul_assoc, mul_left_comm, mul_comm]
  have h' := congrArg (famMap (algebraMap κ Ω) b) h
  rw [map_mul, map_mul, fibreUnit_coe_zero, fibreUnit_coe_one, fibreUnit_coe_two,
    famMap_algebraMap, famMap_algebraMap, famMap_algebraMap] at h'
  simp only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one] at h'
  rw [map_mul]
  linear_combination h'

omit [Fact p.Prime] in
theorem character_congr {A : Type} [CommRing A] {k : Type} [Field k] [Fintype k] [Algebra k A]
    [ConnectedSpace (Spec (.of A))] {x : GeometricPoint (Spec (.of A))} {f f' : Aˣ} (e : f = f')
    (p : (finiteEtaleFiberFunctor x).obj (Kummer.cover k f))
    (p' : (finiteEtaleFiberFunctor x).obj (Kummer.cover k f')) :
    Kummer.character k f x p = Kummer.character k f' x p' := by
  subst e
  exact Kummer.character_eq k f x p p'

/-- **Fibre-specific input (leaf L1.A3a-fibre).**  On the fibre `𝔸¹_κ ∖ {0, 1, 1/b}` over a finite
field
`κ`, for a non-trivial character `χ` of `𝔽_p^×`, the Kummer character
`χ(φ_w) χ(φ_{w-1})⁻¹ χ(φ_{bw-1})⁻¹` is non-trivial on the geometric fundamental group
`ker (π₁(fibre) → π₁(Spec κ))`; the local monodromy at `w = 0` is `χ`, which is non-trivial. -/
theorem exists_geometric_kummer_ne_one (_hb0 : b ≠ 0) (_hb1 : b ≠ 1) {ℓ : ℕ} [Fact ℓ.Prime]
    (χ : (ZMod p)ˣ →* ℚ_[ℓ]ˣ) (hχ : χ ≠ 1)
    (p₀ : ∀ i, (finiteEtaleFiberFunctor x).obj (Kummer.cover (ZMod p) (fibreUnit b i))) :
    ∃ g : EtaleFundamentalGroup (Spec (.of (famRing b))) x,
      etaleFundamentalGroupMap (famStructure κ b) x g = 1 ∧
      χ (Kummer.character (ZMod p) (fibreUnit b 0) x (p₀ 0) g) *
        (χ (Kummer.character (ZMod p) (fibreUnit b 1) x (p₀ 1) g))⁻¹ *
        (χ (Kummer.character (ZMod p) (fibreUnit b 2) x (p₀ 2) g))⁻¹ ≠ 1 := by
  obtain ⟨c, hc⟩ : ∃ c, χ c ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ (MonoidHom.ext h)
  obtain ⟨pF⟩ := Kummer.nonempty_fiber (ZMod p) (fibreRatio b) x
  obtain ⟨g, hg1, hg2⟩ := exists_geometric_kummer_character_eq b x (fibreRatio b)
    (fun Ω _ _ => fibreRatio_base_change b Ω) c pF
  refine ⟨g, hg1, ?_⟩
  obtain ⟨pFu⟩ := Kummer.nonempty_fiber (ZMod p) (fibreRatio b * fibreUnit b 1) x
  obtain ⟨pP⟩ := Kummer.nonempty_fiber (ZMod p)
    (fibreRatio b * fibreUnit b 1 * fibreUnit b 2) x
  have e1 : fibreRatio b * fibreUnit b 1 * fibreUnit b 2 = fibreUnit b 0 := by
    simp [fibreRatio, mul_assoc, mul_left_comm, mul_comm]
  have m1 := Kummer.character_mul (ZMod p) (fibreRatio b * fibreUnit b 1) x (fibreUnit b 2)
    pP pFu (p₀ 2)
  have m2 := Kummer.character_mul (ZMod p) (fibreRatio b) x (fibreUnit b 1)
    pFu pF (p₀ 1)
  have m3 := character_congr (k := ZMod p) (x := x) e1 pP (p₀ 0)
  have key : Kummer.character (ZMod p) (fibreUnit b 0) x (p₀ 0) g =
      Kummer.character (ZMod p) (fibreRatio b) x pF g *
        Kummer.character (ZMod p) (fibreUnit b 1) x (p₀ 1) g *
        Kummer.character (ZMod p) (fibreUnit b 2) x (p₀ 2) g := by
    rw [← m3, m1, m2]
    rfl
  rw [key, map_mul, map_mul, hg2]
  simpa [mul_assoc] using hc

end FibreKummer

end DirichletWeylBound.CharSum
