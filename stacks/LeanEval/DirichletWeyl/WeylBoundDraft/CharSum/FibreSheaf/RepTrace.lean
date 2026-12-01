module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.RepBasePoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafRestrictionIsogeny
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationMap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Trace formula for `ℓ`-adic sheaves isogenous to a representation sheaf

For a smooth curve `X` over a finite field `k` and an `ℓ`-adic sheaf `F` isogenous to the
representation sheaf `ℱ_ρ` of a continuous character `ρ`, the alternating trace of `Frob^n` on
`H^i_c(X_k̄, F)` is the closed-point sum `Σ_{deg y ∣ n} deg y * Tr(ρ(F_y)^{n/deg y})`
(copy of `Curve.traceFormula_closed` for a general curve).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
    Stacks.Frobenius

universe u

namespace Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)
  [IsNoetherian X.1]

/-- **Trace formula for a representation sheaf on a smooth curve (closed-point form).** -/
theorem LAdicSheaf.finsum_trace_representationSheaf_eq [SmoothOfRelativeDimension 1 f]
    [ConnectedSpace X.1] (hℓ : ℓ ≠ p) (x : GeometricPoint X.1) {r : ℕ}
    (ρ : EtaleFundamentalGroup X.1 x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ) (n : ℕ)
    (hn : 1 ≤ n) :
    ∑ᶠ (y : closedPoints X.1) (_ : residueDegree f y.1 ∣ n),
        (residueDegree f y.1 : ℚ_[ℓ]) *
          (((ρ (geometricFrobeniusFamily f x y) : GL (Fin r) ℚ_[ℓ]) :
            Matrix (Fin r) (Fin r) ℚ_[ℓ]) ^ (n / residueDegree f y.1)).trace =
      ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
        LinearMap.trace ℚ_[ℓ] _
          ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard
            (LAdicSheaf.representationSheaf B X x ρ hρ) (i : ℤ)).hom ^ n) := by
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have key := fun (F : LAdicSheaf.{u, u + 1} B X ℓ) htr n hn =>
    LAdicSheaf.finsum_trace_pow_eq_of_traceFormula B X ℓ f j kbar p q hcard F htr n hn
  have := key (LAdicSheaf.representationSheaf B X x ρ hρ)
    (fun k' _ _ _ _ _ _ _ _ q' hcard' => ?_) n (by omega)
  · have h3 := LAdicSheaf.finsum_trace_pow_eq_sum_range_three B X ℓ f j kbar p q hcard
      (by exact LAdicSheaf.representationSheaf B X x ρ hρ) n
    refine Eq.trans ?_ (this.trans h3)
    refine finsum_congr fun y => finsum_congr fun _ => ?_
    rw [trace_rationalStalkFrobenius_representationSheaf_pow B X x f ρ hρ y]
  · have hac : IsAlgClosure k' kbar :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) k'⟩
    exact (LAdicSheaf.traceFormula B (fieldExtensionScheme B X f k') ℓ
      _ _ kbar p q' hcard' hℓ _).2.2

end

section Isogeny

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.1 X.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [IsNoetherian X.1]
  {k : Type u} [Field k] [Fintype k] (f : X.1 ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
  (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ q)

/-- **Isogenous `ℓ`-adic sheaves have the same traces of powers of Frobenius on `H^i_c`.** -/
theorem LAdicSheaf.trace_frobenius_pow_eq_of_isogenous {F G : LAdicSheaf B X ℓ}
    (h : LAdicSheaf.Isogenous (ℓ := ℓ) B F G) (i : ℤ) (n : ℕ) :
    LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F
          i).hom ^ n) =
      LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard G
          i).hom ^ n) := by
  obtain ⟨φ, ψ, N, h₁, h₂⟩ := h
  let e := LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso B X ℓ f j kbar φ ψ N
    h₁ h₂ i
  have hcomm := LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso_hom_pullback B X
    ℓ f j kbar φ ψ N h₁ h₂ i
    (canonicalCompactSupportFrobeniusNatTrans.{u, 0} ℤ_[ℓ] f j kbar p q hcard)
  have hconj : (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard
      G i).hom = e.toLinearEquiv.conj
        (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F
          i).hom := by
    rw [LinearEquiv.conj_apply]
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
    have := congrArg (fun g => g.hom y) hcomm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact this
  have hpow : ∀ m : ℕ, (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q
      hcard G i).hom ^ m = e.toLinearEquiv.conj
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j kbar p q hcard F
          i).hom ^ m) := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero]; ext v; simp [LinearEquiv.conj_apply]
    | succ m ih => rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        LinearEquiv.conj_comp, ih, hconj]
  rw [hpow]
  exact (LinearMap.trace_conj' _ e.toLinearEquiv).symm

end Isogeny

section FrobeniusEntry

theorem matrix_fin_one_mul_apply {R : Type*} [CommRing R] (A B : Matrix (Fin 1) (Fin 1) R) :
    (A * B) 0 0 = A 0 0 * B 0 0 := by
  simp [Matrix.mul_apply]

/-- Conjugation does not change the entry of a `GL₁`-element. -/
theorem glFinOne_conj_apply {R : Type*} [CommRing R] (a b : GL (Fin 1) R) :
    ((a * b * a⁻¹ : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) 0 0 =
      (b : Matrix (Fin 1) (Fin 1) R) 0 0 := by
  have h : (a : Matrix (Fin 1) (Fin 1) R) 0 0 * ((a⁻¹ : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) 0
      0
      = 1 := by
    rw [← matrix_fin_one_mul_apply, ← Units.val_mul, mul_inv_cancel]; simp
  rw [Units.val_mul, Units.val_mul, matrix_fin_one_mul_apply, matrix_fin_one_mul_apply]
  calc _ = (b : Matrix (Fin 1) (Fin 1) R) 0 0 * (a 0 0 * (a⁻¹ : GL (Fin 1) R) 0 0) := by ring
    _ = _ := by rw [h, mul_one]

theorem matrix_trace_pow_fin_one {R : Type*} [CommRing R] (M : Matrix (Fin 1) (Fin 1) R) (m : ℕ) :
    (M ^ m).trace = (M 0 0) ^ m := by
  have : ∀ m : ℕ, (M ^ m) 0 0 = (M 0 0) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, Matrix.mul_apply, ih]
  simp [Matrix.trace, this]

theorem glFinOne_pow_apply {R : Type*} [CommRing R] (b : GL (Fin 1) R) (n : ℕ) :
    ((b ^ n : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) 0 0 =
      ((b : Matrix (Fin 1) (Fin 1) R) 0 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Units.val_mul, matrix_fin_one_mul_apply, ih, pow_succ]

end FrobeniusEntry

section FrobeniusRep

variable {X Z Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Z] [ConnectedSpace Y]
  {k₁ k₂ : Type u} [Field k₁] [Finite k₁] [Field k₂] [Finite k₂]

/-- **Frobenius of a pulled-back character.**  Let `ρ(γ) = τ(φ_t(f_* ι_* γ))` be the character of
`π₁(Y, v)` obtained from a character `τ` of `π₁(X, x₀)` by restriction along `Y ⟶ Z ⟶ X` and a
change of base point `t`.  For a closed point `w` of `Y` lying over a closed point of `X`, the value
`ρ(F_w)` is `τ(F_{g w})^{[κ(w):κ(g w)]}` (all entries of `GL₁`). -/
theorem entry_representation_geometricFrobeniusFamily
    (g₁ : Y ⟶ Z) (g₂ : Z ⟶ X) (fY : Y ⟶ Spec (.of k₁)) [LocallyOfFiniteType fY]
    (fX : X ⟶ Spec (.of k₂)) [LocallyOfFiniteType fX]
    (x₀ : GeometricPoint X) (v : GeometricPoint Y) {R : Type*} [CommRing R]
    (τ : EtaleFundamentalGroup X x₀ →* GL (Fin 1) R)
    (t : finiteEtaleFiberFunctor x₀ ≅ finiteEtaleFiberFunctor ((v.map g₁).map g₂))
    (ρ : EtaleFundamentalGroup Y v →* GL (Fin 1) R)
    (hρ : ∀ γ, ρ γ = τ (etaleFundamentalGroupBasePointHom t
        (etaleFundamentalGroupMap g₂ (v.map g₁) (etaleFundamentalGroupMap g₁ v γ))))
    (w : closedPoints Y) (hy : (g₁ ≫ g₂).base w.1 ∈ closedPoints X) :
    ((ρ (geometricFrobeniusFamily fY v w) : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) 0 0 =
      (((τ (geometricFrobeniusFamily fX x₀ ⟨(g₁ ≫ g₂).base w.1, hy⟩) : GL (Fin 1) R) :
        Matrix (Fin 1) (Fin 1) R) 0 0) ^ residueFieldMapDegree (g₁ ≫ g₂) w := by
  classical
  have hw := finite_residueField fY w.1 w.2
  have hx := finite_residueField fX _ hy
  set g := g₁ ≫ g₂ with hg
  set T' := (nonempty_finiteEtaleFiberFunctorIso Y (geometricPointAt Y w.1) v).some with hT'
  set T₁ := (nonempty_finiteEtaleFiberFunctorIso X (geometricPointAt X (g.base w.1)) (v.map g)).some
    with hT₁
  set T₀ := (nonempty_finiteEtaleFiberFunctorIso X (geometricPointAt X (g.base w.1)) x₀).some
    with hT₀
  obtain ⟨h, hh⟩ := exists_etaleFundamentalGroupMap_element_eq_conj_pow g v w hy T' T₁
  set c := fiberFunctorMapCompIso g₁ g₂ v with hc
  set E := (frobeniusDataOfPath (v.map g) ⟨g.base w.1, hy⟩ T₁).element with hE
  set e := residueFieldMapDegree g w with he
  -- the Frobenius at `w`
  have hF : geometricFrobeniusFamily fY v w = (frobeniusDataOfPath v w T').element⁻¹ := rfl
  have hF₀ : geometricFrobeniusFamily fX x₀ ⟨g.base w.1, hy⟩ =
      (frobeniusDataOfPath x₀ ⟨g.base w.1, hy⟩ T₀).element⁻¹ := rfl
  -- transport of `E` to `x₀`
  set D₁ := frobeniusDataOfPath (v.map g) ⟨g.base w.1, hy⟩ T₁ with hD₁
  set P : finiteEtaleFiberFunctor (geometricPointAt X (g.base w.1)) ≅ finiteEtaleFiberFunctor x₀ :=
    T₁ ≪≫ c ≪≫ t.symm with hP
  have hÊ : etaleFundamentalGroupBasePointHom t (etaleFundamentalGroupMulEquiv c E) =
      (frobeniusDataOfPath x₀ ⟨g.base w.1, hy⟩ P).element := by
    apply (etaleFundamentalGroupMulEquiv t).injective
    rw [etaleFundamentalGroupMulEquiv_basePointHom]
    change _ = etaleFundamentalGroupMulEquiv t (etaleFundamentalGroupMulEquiv
      (D₁.path ≪≫ c ≪≫ t.symm) D₁.localElement)
    rw [← etaleFundamentalGroupMulEquiv_trans]
    have : (D₁.path ≪≫ c ≪≫ t.symm) ≪≫ t = D₁.path ≪≫ c := by
      ext1; simp
    rw [this, etaleFundamentalGroupMulEquiv_trans]
    rfl
  let s : EtaleFundamentalGroup X x₀ := Aut.of (P.symm ≪≫ T₀ : finiteEtaleFiberFunctor x₀ ≅
      finiteEtaleFiberFunctor x₀)
  have hg : (frobeniusDataOfPath x₀ ⟨g.base w.1, hy⟩ T₀).element =
      s * (frobeniusDataOfPath x₀ ⟨g.base w.1, hy⟩ P).element * s⁻¹ := by
    rw [← FrobeniusData.element_path_trans]
    congr 2
    simp only [s, frobeniusDataOfPath]
    exact (Iso.self_symm_id_assoc P T₀).symm
  have hF₁ : geometricFrobeniusFamily fX x₀ ⟨g.base w.1, hy⟩ =
      s * (frobeniusDataOfPath x₀ ⟨g.base w.1, hy⟩ P).element⁻¹ * s⁻¹ := by
    change (frobeniusDataOfPath x₀ ⟨g.base w.1, hy⟩ T₀).element⁻¹ = _
    rw [hg]
    group
  let Ψ : EtaleFundamentalGroup X (v.map g) →* EtaleFundamentalGroup X x₀ :=
    (etaleFundamentalGroupBasePointHom t).toMonoidHom.comp
      (etaleFundamentalGroupMulEquiv c).toMonoidHom
  have hΨ : ∀ y, Ψ y = etaleFundamentalGroupBasePointHom t (etaleFundamentalGroupMulEquiv c y) :=
    fun _ => rfl
  have h1 : ρ (geometricFrobeniusFamily fY v w) =
      τ (Ψ (etaleFundamentalGroupMap g v (geometricFrobeniusFamily fY v w))) := by
    rw [hρ, hΨ, etaleFundamentalGroupMulEquiv_mapCompIso]
  have h2 : etaleFundamentalGroupMap g v (geometricFrobeniusFamily fY v w) =
      (h * E ^ e * h⁻¹)⁻¹ := by
    rw [hF, map_inv, hh]
  have h3 : ρ (geometricFrobeniusFamily fY v w) =
      τ (Ψ h) * ((τ (Ψ E))⁻¹) ^ e * (τ (Ψ h))⁻¹ := by
    rw [h1, h2]
    simp only [map_inv, map_mul, map_pow, mul_inv_rev, inv_inv, inv_pow, mul_assoc]
  have h4 : τ (geometricFrobeniusFamily fX x₀ ⟨g.base w.1, hy⟩) =
      τ s * (τ (Ψ E))⁻¹ * (τ s)⁻¹ := by
    rw [hF₁, ← hÊ, ← hΨ]
    simp only [map_inv, map_mul]
  rw [h3, h4, glFinOne_conj_apply, glFinOne_conj_apply, glFinOne_pow_apply]

end FrobeniusRep

end Stacks.EtaleCohomology

end
