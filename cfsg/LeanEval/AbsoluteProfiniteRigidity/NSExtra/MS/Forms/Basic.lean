module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Transfer
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Basic

/-!
# Forms families: linear-algebra vocabulary and the family data

`BLUEPRINT-MSForms.md` §§2 and 4.  Vocabulary for the APR overlay proving the Mann–Shalev class bound
for the classical families (cf. Kleidman–Liebeck, ch. 2 for the groups and forms involved).
Subgroups `H ≤ GL ι K` act on `V = ι → K` by `mulVec`.  We fix a
nondegenerate `ε`-hermitian form `B = matForm J σ` (`ClassNum.matForm`: `B u v = u ⬝ᵥ J *ᵥ σ(v)`;
alternating, symmetric, hermitian, or the polar form of a quadratic form).

`FormFamilyData Ŝ G J σ` collects what the scheme lemmas need about a classical group
`Ŝ ≤ GL ι K` (`Sp`, `SU`, `Ω`): `Ŝ` preserves `B`, acts absolutely irreducibly, every
automorphism of `StatedProj Ŝ` is semilinear, semilinear normalisers of `Ŝ` are semilinear
similitudes of `B`, and `G` (isometries or similitudes, used for orbit counts) normalises `Ŝ`.
`LargeSimple Ŝ` records that `StatedProj Ŝ` is a large simple group (order `> |K|^(2 dim)`, minimal
index `> dim`), as needed for properness of the schemes.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- The action of `g ∈ GL ι K` on subspaces of `ι → K`. -/
noncomputable def gmap (g : GL ι K) (W : Submodule K (ι → K)) : Submodule K (ι → K) :=
  W.map (Matrix.toLin' (g : Matrix ι ι K))

/-- `W` is invariant under `H`. -/
def IsInvSub (H : Subgroup (GL ι K)) (W : Submodule K (ι → K)) : Prop :=
  ∀ h ∈ H, ∀ v ∈ W, (h : Matrix ι ι K) *ᵥ v ∈ W

/-- `H` acts irreducibly: no invariant subspaces other than `⊥` and `⊤`. -/
def IsIrred (H : Subgroup (GL ι K)) : Prop :=
  ∀ W, IsInvSub H W → W = ⊥ ∨ W = ⊤

/-- `K^ι` is a semisimple `H`-module: every invariant subspace has an invariant complement. -/
def IsSemisimpleRep (H : Subgroup (GL ι K)) : Prop :=
  ∀ W, IsInvSub H W → ∃ W', IsInvSub H W' ∧ IsCompl W W'

/-- The commutant of `H` in `M_ι(K)`. -/
def commutant (H : Subgroup (GL ι K)) : Subalgebra K (Matrix ι ι K) where
  carrier := {X | ∀ h ∈ H, X * (h : Matrix ι ι K) = (h : Matrix ι ι K) * X}
  mul_mem' {X Y} hX hY h hh := by rw [mul_assoc, hY h hh, ← mul_assoc, hX h hh, mul_assoc]
  add_mem' {X Y} hX hY h hh := by rw [add_mul, mul_add, hX h hh, hY h hh]
  algebraMap_mem' c h _ := by simp [Algebra.algebraMap_eq_smul_one]

/-- The commutant of `H` consists of scalars. -/
def IsScalarCommutant (H : Subgroup (GL ι K)) : Prop :=
  ∀ X ∈ commutant H, ∃ c : K, X = c • 1

/-- The centre of the commutant of `H`. -/
def commCenter (H : Subgroup (GL ι K)) : Subalgebra K (Matrix ι ι K) where
  carrier := {X | X ∈ commutant H ∧ ∀ Y ∈ commutant H, X * Y = Y * X}
  mul_mem' {X Y} hX hY := ⟨(commutant H).mul_mem hX.1 hY.1, fun Z hZ => by
    rw [mul_assoc, hY.2 Z hZ, ← mul_assoc, hX.2 Z hZ, mul_assoc]⟩
  add_mem' {X Y} hX hY := ⟨(commutant H).add_mem hX.1 hY.1, fun Z hZ => by
    rw [add_mul, mul_add, hX.2 Z hZ, hY.2 Z hZ]⟩
  algebraMap_mem' c := ⟨(commutant H).algebraMap_mem c, fun Z _ => by
    simp [Algebra.algebraMap_eq_smul_one]⟩

/-- The normaliser in `GL ι K` of a set of matrices. -/
def normSet (C : Set (Matrix ι ι K)) : Subgroup (GL ι K) where
  carrier := {g | ∀ X, X ∈ C ↔ (g : Matrix ι ι K) * X * (g⁻¹ : GL ι K) ∈ C}
  mul_mem' {g h} hg hh X := by
    rw [hh X, hg]
    simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]
  one_mem' X := by simp
  inv_mem' {g} hg X := by
    have := hg ((g⁻¹ : GL ι K) * X * (g : Matrix ι ι K))
    simp only [inv_inv]
    rw [this]
    simp [mul_assoc]

/-- The stabiliser in `GL ι K` of a subspace. -/
def stabSub (W : Submodule K (ι → K)) : Subgroup (GL ι K) where
  carrier := {g | gmap g W = W}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_setOf_eq, gmap] at hg hh ⊢
    rw [Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp, hh, hg]
  one_mem' := by simp [gmap]
  inv_mem' {g} hg := by
    simp only [Set.mem_setOf_eq, gmap] at hg ⊢
    conv_lhs => rw [← hg]
    rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.toLin'_one, Submodule.map_id]

/-- The `B`-orthogonal of a subspace: `{v | ∀ w ∈ W, B w v = 0}`. -/
def perp {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (W : Submodule K (ι → K)) :
    Submodule K (ι → K) where
  carrier := {v | ∀ w ∈ W, B w v = 0}
  add_mem' {u v} hu hv w hw := by rw [map_add, hu w hw, hv w hw, add_zero]
  zero_mem' w _ := by simp
  smul_mem' c v hv w hw := by rw [LinearMap.map_smulₛₗ, hv w hw, smul_zero]

/-- `W` is totally isotropic for `B`. -/
def IsTotIso {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) (W : Submodule K (ι → K)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, B u v = 0

/-- The isometries of `B` in `GL ι K`. -/
def isomGL {σ : K →+* K} (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) : Subgroup (GL ι K) where
  carrier := {g | ∀ u v, B ((g : Matrix ι ι K) *ᵥ u) ((g : Matrix ι ι K) *ᵥ v) = B u v}
  mul_mem' {g h} hg hh u v := by
    simp only [Set.mem_setOf_eq] at hg hh
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, hg, hh]
  one_mem' u v := by simp
  inv_mem' {g} hg u v := by
    have := hg ((g⁻¹ : GL ι K) *ᵥ u) ((g⁻¹ : GL ι K) *ᵥ v)
    simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at this
    exact this.symm

/-- The data of a classical group `Ŝ ≤ GL ι K` with its form, used by the scheme lemmas.
`G` is the group used for orbit counts (isometries of a quadratic form, isometries or
similitudes of `B`); it must normalise `Ŝ`. -/
structure FormFamilyData (Ŝ G : Subgroup (GL ι K)) (σ : K →+* K) (ε : K)
    (B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) : Prop where
  herm : IsEpsHermitian σ ε B
  nondeg : NondegOn B ⊤
  le_isom : Ŝ ≤ isomGL B
  irred : IsIrred Ŝ
  scalarComm : IsScalarCommutant Ŝ
  autSemilinear : AutSemilinear Ŝ
  /-- Semilinear normalisers of `Ŝ` are semilinear similitudes of `B` (Schur's lemma). -/
  semiSim : ∀ (A : GL ι K) (φ : K ≃+* K), SemiNormalizes Ŝ A φ → ∃ c : K, c ≠ 0 ∧
    ∀ u v, B ((A : Matrix ι ι K) *ᵥ fun i => φ (u i)) ((A : Matrix ι ι K) *ᵥ fun i => φ (v i)) =
      c * φ (B u v)
  normalizes : ∀ g ∈ G, SemiNormalizes Ŝ g (RingEquiv.refl K)

/-- `𝒮` lies in at most `b` orbits of `G` acting by conjugation on subgroups of `GL ι K`. -/
def SubgroupOrbitBound (G : Subgroup (GL ι K)) (𝒮 : Set (Subgroup (GL ι K))) (b : ℕ) : Prop :=
  ∃ R : Set (Subgroup (GL ι K)), Nat.card R ≤ b ∧
    ∀ Y ∈ 𝒮, ∃ r ∈ R, ∃ g ∈ G, r.map (MulAut.conj g).toMonoidHom = Y

/-- `𝒲` lies in at most `b` orbits of `G` acting on subspaces. -/
def SubspaceOrbitBound (G : Subgroup (GL ι K)) (𝒲 : Set (Submodule K (ι → K))) (b : ℕ) : Prop :=
  ∃ R : Set (Submodule K (ι → K)), Nat.card R ≤ b ∧ ∀ W ∈ 𝒲, ∃ r ∈ R, ∃ g ∈ G, gmap g r = W

end NikolovSegal.MS.Forms
