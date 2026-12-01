module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AdicCompactSupportCharSeries
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.ConstantSystem

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-E L0: Euler characteristic of an ℓ-adic sheaf = trace of `id` on the perfect level complex

For an ℓ-adic sheaf `F` with flat levels on a separated finite type `X` over a finite field, whose
level complexes `Kₙ = RΓ_c(X_k̄, Fₙ)` are perfect, we show (notes/CS-E3.md §2.4, step L0)

`(∑ᵢ (-1)ⁱ dim_{ℚ_ℓ} Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ) : ZMod (ℓ^(n+1))) = Tr(id | Kₙ)`

by taking `m = 0` in
`LAdicSheaf.alternating_trace_pow_rationalGeometricCompactlySupportedFrobenius`, and that
`Tr(id | Kₙ)` is the alternating sum of the ranks of any bounded free model of `Kₙ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
open Stacks.Frobenius Stacks.InverseSystem CategoryTheory.FilteredDerived Stacks.Trace

universe u v

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ)

variable [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
  ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
    (SmallEtale.topology B S.1 S.property)
    (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
variable [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
  HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [∀ n : ℕ, HasWeakSheafify
  (SmallEtale.topology B X.1 X.property)
  (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
variable [AlgebraicGeometry.IsNoetherian X.1] [Fact ℓ.Prime]

variable {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- A Noetherian scheme in a big étale site is quasi-separated (declared early, in a light import
context, so that the instance search is cheap in files importing heavy trace-formula libraries). -/
instance quasiSeparatedSpace_obj_of_isNoetherian : QuasiSeparatedSpace X.obj := by
  infer_instance

/-- A Noetherian scheme in a big étale site is compact. -/
instance compactSpace_obj_of_isNoetherian : CompactSpace X.obj := by
  infer_instance

section Rank

/-- The trace of the identity on a finite free module over a commutative ring is its rank. -/
theorem eval_projectiveModuleTrace_id_of_free {R : Type u} [CommRing R] [Nontrivial R] (P : Type v)
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Free R P] :
    commutativeAdditiveCommutatorQuotientEval R
      (projectiveModuleTrace R P (LinearMap.id : Module.End R P)) =
      (Module.finrank R P : R) := by
  classical
  let b := Module.Free.chooseBasis R P
  rw [projectiveModuleTrace_eq_of_split R P _ (ι := Module.Free.ChooseBasisIndex R P)
    b.equivFun.symm.toLinearMap b.equivFun.toLinearMap (by ext; simp)]
  have : (b.equivFun.toLinearMap.comp ((LinearMap.id : Module.End R P).comp
      b.equivFun.symm.toLinearMap)) = LinearMap.id := by ext; simp
  rw [this, freeModuleTrace_apply]
  have h2 : commutativeAdditiveCommutatorQuotientEval R
      (additiveCommutatorQuotientMk R
        (∑ i, (LinearMap.id : Module.End R (Module.Free.ChooseBasisIndex R P → R))
          (standardBasisVector R _ i) i)) = ∑ i : Module.Free.ChooseBasisIndex R P, (1 : R) := by
    simp [commutativeAdditiveCommutatorQuotientEval, additiveCommutatorQuotientMk,
      standardBasisVector]
  rw [h2, Module.finrank_eq_card_chooseBasisIndex]
  simp

/-- **Trace of `id` on a perfect complex = alternating rank of a bounded free model.**  For a tower
`T` of perfect complexes and any bounded complex `P` of finite free `ℤ/ℓⁿ⁺¹`-modules representing
`Kₙ`, `Tr(id | Kₙ) = ∑ᵢ (-1)ⁱ rank Pⁱ`. -/
theorem traceAtLevel_pow_zero_eq_alternating_rank {ℓ : ℕ} [Fact ℓ.Prime]
    (T : PerfectTower.{v} ℓ) (n : ℕ)
    (P : CochainComplex (ModuleCat.{v} (ZMod (ℓ ^ (n + 1)))) ℤ)
    (hP : finiteProjectiveComplex (ZMod (ℓ ^ (n + 1))) P)
    (e : DerivedCategory.Q.obj P ≅ T.obj n)
    (hfree : ∀ i, Module.Free (ZMod (ℓ ^ (n + 1))) (P.X i)) :
    traceAtLevel (T.pow 0) n =
      ∑ᶠ i : ℤ, (if Even i then (1 : ZMod (ℓ ^ (n + 1))) else -1) *
        (Module.finrank (ZMod (ℓ ^ (n + 1))) (P.X i) : ZMod (ℓ ^ (n + 1))) := by
  have : Nontrivial (ZMod (ℓ ^ (n + 1))) := by
    have : NeZero (ℓ ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    have : Fact (1 < ℓ ^ (n + 1)) :=
      ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : ℓ.Prime).one_lt⟩
    exact ZMod.nontrivial _
  unfold traceAtLevel
  rw [perfectDerivedTrace_eq_alternatingTrace _ ((T.pow 0).perfectObj n) ((T.pow 0).endo n) P hP
    e (𝟙 P) (by change _ = e.hom ≫ 𝟙 _ ≫ e.inv; simp)]
  unfold alternatingTrace
  have hfin := finite_nonzero_degrees _ P hP
  rw [map_finsum _ (hfin.subset ?_)]
  · refine finsum_congr fun i => ?_
    let : Module.Projective (ZMod (ℓ ^ (n + 1))) (P.X i) := (hP.2 i).1
    let : Module.Finite (ZMod (ℓ ^ (n + 1))) (P.X i) := (hP.2 i).2
    have := hfree i
    have h1 := eval_projectiveModuleTrace_id_of_free (R := ZMod (ℓ ^ (n + 1))) (P.X i)
    split_ifs
    · simpa using h1
    · simpa using h1
  · intro i hi
    by_contra hz
    apply hi
    have hz' : IsZero (P.X i) := not_not.1 hz
    have h0 : ((𝟙 P : P ⟶ P).f i).hom = 0 := by
      ext x
      exact congrArg (fun y => ModuleCat.Hom.hom y x) (hz'.eq_of_src ((𝟙 P : P ⟶ P).f i) 0)
    simp only [h0, projectiveModuleTrace_zero]
    split_ifs <;> simp

end Rank

/-- The Euler characteristic `∑ᵢ (-1)ⁱ dim_{ℚ_ℓ} Hⁱ_c(X_k̄, F ⊗ ℚ_ℓ)` as an integer. -/
noncomputable def eulerChar (F : LAdicSheaf B X ℓ) : ℤ :=
  ∑ᶠ i : ℤ, (if Even i then (1 : ℤ) else -1) *
    (Module.finrank ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) : ℤ)

variable (F : LAdicSheaf B X ℓ) (hF : ∀ n, PowExact ℓ (n + 1) (LAdicSheaf.etaleLevel B X ℓ F n))
  (hP : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
    (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
      (LAdicSheaf.levelComplex B X ℓ F n))))

omit [Fact (Nat.Prime ℓ)] in
/-- `(T.pow 0)` has identity endomorphisms. -/
theorem perfectTower_pow_zero_endo (T : PerfectTower.{u + 1} ℓ) (n : ℕ) :
    (T.pow 0).endo n = 𝟙 _ := rfl

include hF hP in
/-- The Euler characteristic, as an element of `ℤ_ℓ`, is the ℓ-adic trace of the identity tower. -/
theorem coe_eulerChar_eq_padicTrace_pow_zero :
    ((eulerChar B X ℓ f j kbar F : ℤ) : ℤ_[ℓ]) =
      padicTrace ((LAdicSheaf.geometricPerfectTower B X ℓ f j kbar p q hcard F hF hP).pow 0) := by
  have hfin := fun i => LAdicSheaf.finite_rationalGeometricCompactlySupportedCohomology_of_flat B X
    ℓ f j kbar p q hcard F hF hP i
  have hnt := LAdicSheaf.finite_nontrivial_rationalGeometricCompactlySupportedCohomology_of_flat
    B X ℓ f j kbar p q hcard F hF hP
  have h := LAdicSheaf.alternating_trace_pow_rationalGeometricCompactlySupportedFrobenius B X ℓ f j
    kbar p q hcard F hF hP 0
  apply Subtype.val_injective
  rw [← h]
  have hs : Function.support (fun i : ℤ => (if Even i then (1 : ℤ) else -1) *
      (Module.finrank ℚ_[ℓ]
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) : ℤ)) ⊆
      {i : ℤ | Nontrivial
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i)} := by
    intro i hi
    by_contra hn
    have : Subsingleton
        (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j kbar F i) :=
      not_nontrivial_iff_subsingleton.1 hn
    exact hi (by simp [Module.finrank_zero_of_subsingleton])
  have hcast : (((eulerChar B X ℓ f j kbar F : ℤ) : ℤ_[ℓ]) : ℚ_[ℓ]) =
      ((eulerChar B X ℓ f j kbar F : ℤ) : ℚ_[ℓ]) := by simp
  rw [hcast]
  unfold eulerChar
  rw [← eq_intCast (Int.castRingHom ℚ_[ℓ]), map_finsum _ (hnt.subset hs)]
  refine finsum_congr fun i => ?_
  have := hfin i
  rw [pow_zero, Module.End.one_eq_id, LinearMap.trace_id]
  split_ifs <;> simp

include hF hP in
/-- **L0.** The Euler characteristic of `F` reduced mod `ℓ^(n+1)` is the trace of the identity on
the perfect complex `Kₙ = RΓ_c(X_k̄, Fₙ)`. -/
theorem eulerChar_cast_eq_traceAtLevel (n : ℕ) :
    ((eulerChar B X ℓ f j kbar F : ℤ) : ZMod (ℓ ^ (n + 1))) =
      traceAtLevel ((LAdicSheaf.geometricPerfectTower B X ℓ f j kbar p q hcard F hF
        hP).pow 0) n := by
  rw [← toZModPow_padicTrace, ← coe_eulerChar_eq_padicTrace_pow_zero B X ℓ f j kbar p q
    hcard F hF hP]
  simp

/-- **L0 for the constant sheaf.** Specialisation of `eulerChar_cast_eq_traceAtLevel` to
`F = LAdicSheaf.constantSystem B X ℓ` (the hypotheses `hF`, `hP` are `PowExact` of the constant
levels and perfectness of `RΓ_c(X_k̄, ℤ/ℓⁿ⁺¹)`; see `LevelTraceConstant` for the unconditional
form). -/
theorem eulerChar_constantSystem_cast_eq_traceAtLevel
    (hF : ∀ n, PowExact ℓ (n + 1)
      (LAdicSheaf.etaleLevel B X ℓ (LAdicSheaf.constantSystem B X ℓ) n))
    (hP : ∀ n, StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology.{u, 0} (ZMod (ℓ ^ (n + 1))) f j kbar
        (LAdicSheaf.levelComplex B X ℓ (LAdicSheaf.constantSystem B X ℓ) n)))) (n : ℕ) :
    ((eulerChar B X ℓ f j kbar (LAdicSheaf.constantSystem B X ℓ) : ℤ) : ZMod (ℓ ^ (n + 1))) =
      traceAtLevel ((LAdicSheaf.geometricPerfectTower B X ℓ f j kbar p q hcard
        (LAdicSheaf.constantSystem B X ℓ) hF hP).pow 0) n :=
  eulerChar_cast_eq_traceAtLevel B X ℓ f j kbar p q hcard _ hF hP n

end DirichletWeylBound.CharSum
