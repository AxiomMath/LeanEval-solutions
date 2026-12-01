module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Transfer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.EngineDefs

/-!
# Forms families in small rank: the conjugation linear model

`BLUEPRINT-MSForms.md` §5.  For `Ŝ ≤ GL ι K`, the group `S = StatedProj Ŝ` acts faithfully on `M_ι(K)` by conjugation
(`x ↦ (X ↦ x X x⁻¹)`; well defined modulo scalars, faithful since `Z(GL) =` scalars).  If the
automorphisms of `S` (up to a subgroup of index `≤ 6`) are semilinear conjugations normalising `Ŝ`
(`AutSemilinearIdx`; the index-`1` case is `AutSemilinear`, the exceptional cases are
graph/triality automorphisms of `PSp_4(2^f)` and `PΩ⁺_8(q)`),
this is a `MS.LieC.LinearModel S (|ι|²) K` (bounded-dimension engine, after
Nikolov–Segal, Ann. Math. 165 (2007)).  Supporting file for `ClassBoundSmall.lean`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- Every automorphism of `StatedProj Ŝ` in a subgroup of index `≤ 6` is induced by a semilinear
conjugation normalising `Ŝ` (`AutSemilinear` is the case of index `1`; the exceptional cases are
graph/triality automorphisms of `PSp_4(2^f)` and `PΩ⁺_8(q)`). -/
def AutSemilinearIdx (Ŝ : Subgroup (GL ι K)) : Prop :=
  ∃ Γ : Subgroup (MulAut (StatedProj Ŝ)), Γ.index ≤ 6 ∧ ∀ α ∈ Γ, ∃ (A : GL ι K) (φ : K ≃+* K),
    SemiNormalizes Ŝ A φ ∧ ∀ x y : Ŝ, (y : GL ι K) = semiConj A φ x → α (projS Ŝ x) = projS Ŝ y

/-- Fully semilinear automorphisms give `AutSemilinearIdx` (take the subgroup `⊤`, of index `1`). -/
theorem AutSemilinear.idx {Ŝ : Subgroup (GL ι K)} (h : AutSemilinear Ŝ) : AutSemilinearIdx Ŝ :=
  ⟨⊤, by simp, fun α _ => h α⟩

section Generic

variable {S : Type} [Group S] {V : Type} [AddCommGroup V] [Module K V] {N : ℕ}

/-- Matrix of a linear automorphism `F` of `V` in a basis `b`, acting by `mulVec` on coordinates, is `F` read in `b`-coordinates. -/
theorem cbs_toLin'_symm_mulVec (b : Module.Basis (Fin N) K V) (F : V ≃ₗ[K] V) (w : Fin N → K) :
    ((((Matrix.GeneralLinearGroup.toLin' b).symm
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K V |>.symm F)) : GL (Fin N) K) :
        Matrix (Fin N) (Fin N) K) *ᵥ w = b.equivFun (F (b.equivFun.symm w)) := by
  set M := (Matrix.GeneralLinearGroup.toLin' b).symm
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K V |>.symm F) with hM
  have h1 := Matrix.GeneralLinearGroup.toLin'_apply b M (b.equivFun.symm w)
  have h2 : Matrix.GeneralLinearGroup.toLin' b M =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm F := by simp [hM]
  rw [h2] at h1
  have h3 : F (b.equivFun.symm w) = Fintype.linearCombination K ⇑b ((M : Matrix (Fin N) (Fin N) K) *ᵥ b.repr (b.equivFun.symm w)) := h1
  have key : ∀ c, Fintype.linearCombination K ⇑b c = b.equivFun.symm c := by
    intro c; simp [Fintype.linearCombination_apply, Module.Basis.equivFun_symm_apply]
  have hr : b.repr (b.equivFun.symm w) = w := by
    have := b.equivFun.apply_symm_apply w
    rwa [Module.Basis.equivFun_apply] at this
  rw [h3, key, hr]
  exact (b.equivFun.apply_symm_apply _).symm

/-- A `LinearModel` from a faithful representation on a vector space with a basis. -/
noncomputable def cbsLinearModel (b : Module.Basis (Fin N) K V) (ρ : S →* (V ≃ₗ[K] V))
    (hinj : Function.Injective ρ)
    (hsemi : ∃ Γ : Subgroup (MulAut S), Γ.index ≤ 6 ∧ ∀ α ∈ Γ, ∃ σ : K ≃+* K,
      ∃ ψ : V ≃+ V, (∀ (a : K) v, ψ (a • v) = σ a • ψ v) ∧ ∀ (s : S) (v : V),
        ρ (α s) (ψ v) = ψ (ρ s v)) : MS.LieC.LinearModel S N K where
  ρ := ((Matrix.GeneralLinearGroup.toLin' b).symm.toMonoidHom).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm.toMonoidHom.comp ρ)
  inj := by
    intro s t h
    apply hinj
    have := (Matrix.GeneralLinearGroup.toLin' b).symm.injective h
    exact (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm.injective this
  semilin := by
    obtain ⟨Γ, hΓ, h⟩ := hsemi
    refine ⟨Γ, hΓ, fun α hα => ?_⟩
    obtain ⟨σ, ψ, hψ, hρ⟩ := h α hα
    refine ⟨σ, b.equivFun.toAddEquiv.symm.trans (ψ.trans b.equivFun.toAddEquiv), ?_, ?_⟩
    · intro a v
      simp [hψ]
    · intro s v
      have e1 := cbs_toLin'_symm_mulVec b (ρ (α s)) 
      have e2 := cbs_toLin'_symm_mulVec b (ρ s)
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, e1, e2]
      simp [hρ]

end Generic

section Conj

variable (ι K)

/-- Conjugation `X ↦ g X g⁻¹` on `M_ι(K)`. -/
def cbsConj (g : GL ι K) : Matrix ι ι K ≃ₗ[K] Matrix ι ι K where
  toFun X := (g : Matrix ι ι K) * X * ((g⁻¹ : GL ι K) : Matrix ι ι K)
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by simp
  invFun X := ((g⁻¹ : GL ι K) : Matrix ι ι K) * X * (g : Matrix ι ι K)
  left_inv X := by
    simp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.mul_one]
  right_inv X := by
    simp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one]

/-- The conjugation action of `g` on `M_ι(K)` is `X ↦ g X g⁻¹`. -/
theorem cbsConj_apply (g : GL ι K) (X : Matrix ι ι K) :
    cbsConj ι K g X = (g : Matrix ι ι K) * X * ((g⁻¹ : GL ι K) : Matrix ι ι K) := rfl

/-- Conjugation as a homomorphism `GL ι K → Aut(M_ι(K))`. -/
def cbsConjHom : GL ι K →* (Matrix ι ι K ≃ₗ[K] Matrix ι ι K) where
  toFun := cbsConj ι K
  map_one' := by ext X : 1; simp [cbsConj_apply]
  map_mul' g h := by
    ext X : 1
    simp only [cbsConj_apply, LinearEquiv.mul_apply, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

variable {ι K}

/-- Conjugation by `g` on `M_ι(K)` is trivial iff `g` is a scalar matrix. -/
theorem cbsConjHom_eq_one_iff {g : GL ι K} : cbsConjHom ι K g = 1 ↔ g ∈ StatedScalars ι K := by
  constructor
  · intro h
    rw [StatedScalars, ← Matrix.GeneralLinearGroup.center_eq_range_scalar, Subgroup.mem_center_iff]
    intro z
    have h1 : (g : Matrix ι ι K) * (z : Matrix ι ι K) * ((g⁻¹ : GL ι K) : Matrix ι ι K) =
        (z : Matrix ι ι K) := by
      have := LinearEquiv.congr_fun h (z : Matrix ι ι K)
      simpa [cbsConjHom, cbsConj_apply] using this
    apply Units.ext
    have hgi : ((g⁻¹ : GL ι K) : Matrix ι ι K) * (g : Matrix ι ι K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    have h2 : (g : Matrix ι ι K) * (z : Matrix ι ι K) = (z : Matrix ι ι K) * (g : Matrix ι ι K) := by
      calc (g : Matrix ι ι K) * (z : Matrix ι ι K)
          = ((g : Matrix ι ι K) * (z : Matrix ι ι K) * ((g⁻¹ : GL ι K) : Matrix ι ι K)) *
              (g : Matrix ι ι K) := by rw [Matrix.mul_assoc _ ((g⁻¹ : GL ι K) : Matrix ι ι K), hgi, Matrix.mul_one]
        _ = _ := by rw [h1]
    exact h2.symm
  · rintro ⟨a, rfl⟩
    ext X : 1
    have hc : ((Matrix.GeneralLinearGroup.scalar ι a : GL ι K) : Matrix ι ι K) =
        Matrix.scalar ι (a : K) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply]
    have hgm : (Matrix.GeneralLinearGroup.scalar ι a : Matrix ι ι K) *
        (((Matrix.GeneralLinearGroup.scalar ι a)⁻¹ : GL ι K) : Matrix ι ι K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    have hcomm : (Matrix.GeneralLinearGroup.scalar ι a : Matrix ι ι K) * X =
        X * (Matrix.GeneralLinearGroup.scalar ι a : Matrix ι ι K) := by
      rw [hc]; exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) X
    show (Matrix.GeneralLinearGroup.scalar ι a : Matrix ι ι K) * X * _ = X
    rw [hcomm, Matrix.mul_assoc, hgm, Matrix.mul_one]

/-- Matrix formula for a semilinear conjugation: `x ↦ A · φ(x) · A⁻¹`. -/
theorem cbs_semiConj_val (A : GL ι K) (φ : K ≃+* K) (x : GL ι K) :
    ((semiConj A φ x : GL ι K) : Matrix ι ι K) =
      (A : Matrix ι ι K) * (x : Matrix ι ι K).map φ * ((A⁻¹ : GL ι K) : Matrix ι ι K) := rfl

variable (Ŝ : Subgroup (GL ι K))

/-- The conjugation representation of `StatedProj Ŝ` on `M_ι(K)`. -/
noncomputable def cbsRho : StatedProj Ŝ →* (Matrix ι ι K ≃ₗ[K] Matrix ι ι K) :=
  QuotientGroup.lift _ ((cbsConjHom ι K).comp Ŝ.subtype) (fun x hx => cbsConjHom_eq_one_iff.2 hx)

/-- `cbsRho` on the class of `x ∈ Ŝ` is conjugation by `x`. -/
theorem cbsRho_mk (x : Ŝ) : cbsRho Ŝ (projS Ŝ x) = cbsConjHom ι K x := rfl

/-- The conjugation representation `cbsRho` of `StatedProj Ŝ` on `M_ι(K)` is faithful. -/
theorem cbsRho_injective : Function.Injective (cbsRho Ŝ) := by
  rw [injective_iff_map_eq_one]
  intro s hs
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s
  have := cbsConjHom_eq_one_iff.1 hs
  exact (QuotientGroup.eq_one_iff x).2 this

/-- The semilinear map `X ↦ A φ(X) A⁻¹` on `M_ι(K)`. -/
def cbsPsi (A : GL ι K) (φ : K ≃+* K) : Matrix ι ι K ≃+ Matrix ι ι K where
  toFun X := (A : Matrix ι ι K) * X.map φ * ((A⁻¹ : GL ι K) : Matrix ι ι K)
  invFun X := (((A⁻¹ : GL ι K) : Matrix ι ι K) * X * (A : Matrix ι ι K)).map φ.symm
  left_inv X := by
    have h1 : ((A⁻¹ : GL ι K) : Matrix ι ι K) * (A : Matrix ι ι K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    have h2 : (A : Matrix ι ι K) * ((A⁻¹ : GL ι K) : Matrix ι ι K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    simp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1,
      Matrix.mul_one]
    ext i j; simp
  right_inv X := by
    have h1 : ((A⁻¹ : GL ι K) : Matrix ι ι K) * (A : Matrix ι ι K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    have h2 : (A : Matrix ι ι K) * ((A⁻¹ : GL ι K) : Matrix ι ι K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    simp only
    have : ((((A⁻¹ : GL ι K) : Matrix ι ι K) * X * (A : Matrix ι ι K)).map φ.symm).map φ =
        ((A⁻¹ : GL ι K) : Matrix ι ι K) * X * (A : Matrix ι ι K) := by
      ext i j; simp only [Matrix.map_apply, RingEquiv.apply_symm_apply]
    rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Matrix.map_add]

/-- `cbsPsi A φ` is `φ`-semilinear: it sends `a • X` to `φ a • cbsPsi A φ X`. -/
theorem cbsPsi_smul (A : GL ι K) (φ : K ≃+* K) (a : K) (X : Matrix ι ι K) :
    cbsPsi A φ (a • X) = φ a • cbsPsi A φ X := by
  have h : (a • X).map φ = φ a • X.map φ := by ext i j; simp
  change (A : Matrix ι ι K) * (a • X).map φ * ((A⁻¹ : GL ι K) : Matrix ι ι K) = φ a • _
  rw [h, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- `cbsPsi A φ` intertwines conjugation by `x` with conjugation by the semilinear conjugate `semiConj A φ x`. -/
theorem cbs_conj_psi (A : GL ι K) (φ : K ≃+* K) (x : GL ι K) (X : Matrix ι ι K) :
    cbsConj ι K (semiConj A φ x) (cbsPsi A φ X) = cbsPsi A φ (cbsConj ι K x X) := by
  have h1 : ((A⁻¹ : GL ι K) : Matrix ι ι K) * (A : Matrix ι ι K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  have hc1 : ∀ Y : Matrix ι ι K, ((A⁻¹ : GL ι K) : Matrix ι ι K) * ((A : Matrix ι ι K) * Y) = Y := by
    intro Y; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hinv : ((semiConj A φ x)⁻¹ : GL ι K) = semiConj A φ x⁻¹ := (map_inv _ _).symm
  rw [cbsConj_apply, cbsConj_apply, hinv, cbs_semiConj_val, cbs_semiConj_val]
  simp only [cbsPsi, AddEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.map_mul, Matrix.mul_assoc, hc1]

/-- The conjugation `LinearModel` of `StatedProj Ŝ` when its automorphisms are semilinear. -/
noncomputable def cbsModel (h : AutSemilinearIdx Ŝ) :
    MS.LieC.LinearModel (StatedProj Ŝ) (Fintype.card (ι × ι)) K :=
  cbsLinearModel ((Matrix.stdBasis K ι ι).reindex (Fintype.equivFin (ι × ι))) (cbsRho Ŝ)
    (cbsRho_injective Ŝ) (by
      obtain ⟨Γ, hΓ, h⟩ := h
      refine ⟨Γ, hΓ, fun α hα => ?_⟩
      obtain ⟨A, φ, hn, hα'⟩ := h α hα
      refine ⟨φ, cbsPsi A φ, cbsPsi_smul A φ, fun s X => ?_⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s
      have hy := hα' x ⟨semiConj A φ x, semiConj_mem hn x.2⟩ rfl
      change cbsRho Ŝ (α (projS Ŝ x)) (cbsPsi A φ X) = cbsPsi A φ (cbsRho Ŝ (projS Ŝ x) X)
      rw [hy]
      exact cbs_conj_psi A φ x X)

end Conj

universe u v in
/-- Transport of a `LinearModel` along an isomorphism of the abstract group. -/
noncomputable def cbsModelOfEquiv {S : Type u} {T : Type v} [Group S] [Group T] (e : S ≃* T)
    {N : ℕ} (L : MS.LieC.LinearModel T N K) : MS.LieC.LinearModel S N K where
  ρ := L.ρ.comp e.toMonoidHom
  inj := L.inj.comp e.injective
  semilin := by
    obtain ⟨Γ, hΓ, h⟩ := L.semilin
    refine ⟨Γ.comap (MulAut.congr e).toMonoidHom, ?_, fun α hα => ?_⟩
    · rw [Subgroup.index_comap_of_surjective _ (MulAut.congr e).surjective]
      exact hΓ
    · obtain ⟨σ, ψ, hψ, hρ⟩ := h _ hα
      refine ⟨σ, ψ, hψ, fun s v => ?_⟩
      have := hρ (e s) v
      simpa [MulAut.congr_apply] using this

end NikolovSegal.MS.Forms
