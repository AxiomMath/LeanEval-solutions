module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The morphism `Spec R ⟶ U` attached to a point of `R^{s+1}` avoiding the arrangement

For a general-position arrangement `A` in `ℙ^s_K`, a `K`-algebra `R` and `x : Fin (s+1) → R`
with `∏ ℓ_i(x)` a unit, we construct `A.projMap R x : Spec R ⟶ A.U` (the map
`x ↦ [x]`) by composing `Spec` of the ring map `K[X]_(∏ ℓ_i) → R`, `a/f^n ↦ a(x)/f(x)^n`, with the
inverse of `Proj.basicOpenIsoSpec`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Limits

namespace ChowlaDraft

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GenPosArrangement

variable {K : Type u} [Field K] {s r : ℕ} (A : GenPosArrangement K s r)
  (R : Type u) [CommRing R] [Algebra K R] (x : Fin (s + 1) → R)

/-- The product `∏ ℓ_i` of all the linear forms. -/
noncomputable def prodForm : MvPolynomial (Fin (s + 1)) K := ∏ i, A.formPoly i

theorem prodForm_mem : A.prodForm ∈ Arrangement.gradedPieces K s (r + 1) :=
  A.prod_formPoly_mem

variable {R x} (hx : IsUnit (MvPolynomial.aeval x A.prodForm))

/-- The ring map `K[X]_{(∏ℓ_i)} → R`, `a/f^n ↦ a(x)/f(x)^n`. -/
noncomputable def projHom :
    HomogeneousLocalization.Away (Arrangement.gradedPieces K s) A.prodForm →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away A.prodForm) A.prodForm
    (g := (MvPolynomial.aeval x : MvPolynomial (Fin (s + 1)) K →ₐ[K] R).toRingHom) hx).comp
    (algebraMap (HomogeneousLocalization.Away (Arrangement.gradedPieces K s) A.prodForm)
      (Localization.Away A.prodForm))

/-- The isomorphism `U ≅ Spec (K[X]_{(∏ℓ_i)})₀`. -/
noncomputable def isoSpecAway : A.U ≅ Spec (.of (HomogeneousLocalization.Away
    (Arrangement.gradedPieces K s) A.prodForm)) :=
  Proj.basicOpenIsoSpec (Arrangement.gradedPieces K s) _ A.prodForm_mem (Nat.succ_pos r)

/-- The morphism `Spec R ⟶ U ⊂ ℙ^s`, `x ↦ [x]`. -/
noncomputable def projMap : Spec (.of R) ⟶ A.U :=
  Spec.map (CommRingCat.ofHom (A.projHom hx)) ≫
    A.isoSpecAway.inv

/-- The composite `Spec R ⟶ U ⟶ Spec K` of `projMap` with the structure map of `U` is the
structure map of `R`, i.e. `projMap` is a morphism over `K`. -/
theorem projMap_toSpec :
    A.projMap hx ≫ A.toSpec = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  have h := Proj.awayι_toSpecZero (Arrangement.gradedPieces K s) A.prodForm A.prodForm_mem
    (Nat.succ_pos r)
  have h1 : A.projMap hx ≫ A.ι = Spec.map (CommRingCat.ofHom (A.projHom hx)) ≫
      Proj.awayι (Arrangement.gradedPieces K s) A.prodForm A.prodForm_mem (Nat.succ_pos r) :=
    Category.assoc _ _ _
  have h2 : A.toSpec = A.ι ≫ Proj.toSpecZero (Arrangement.gradedPieces K s) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (Arrangement.gradedPieces K s 0))) := rfl
  rw [h2, ← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc, ← Category.assoc
    (Proj.awayι _ _ _ _), h, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
  have hc : algebraMap (HomogeneousLocalization.Away (Arrangement.gradedPieces K s) A.prodForm)
      (Localization.Away A.prodForm)
      (HomogeneousLocalization.fromZeroRingHom (Arrangement.gradedPieces K s)
        (Submonoid.powers A.prodForm) (algebraMap K (Arrangement.gradedPieces K s 0) c)) =
      algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm)
        (MvPolynomial.C c) := by
    rw [HomogeneousLocalization.algebraMap_apply]
    change Localization.mk (((algebraMap K (Arrangement.gradedPieces K s 0) c :
      Arrangement.gradedPieces K s 0) : MvPolynomial (Fin (s + 1)) K))
      (1 : Submonoid.powers A.prodForm) = _
    rw [← Localization.mk_one_eq_algebraMap]
    congr 1
  change (IsLocalization.Away.lift (S := Localization.Away A.prodForm) A.prodForm
    (g := (MvPolynomial.aeval x : MvPolynomial (Fin (s + 1)) K →ₐ[K] R).toRingHom) hx)
      (algebraMap _ _ (HomogeneousLocalization.fromZeroRingHom (Arrangement.gradedPieces K s)
        (Submonoid.powers A.prodForm) (algebraMap K (Arrangement.gradedPieces K s 0) c))) = _
  rw [hc]
  simp [IsLocalization.Away.lift]

/-! ### The unit `g = ∏ ℓ_i / ℓ_0^d` -/

/-- `∏_{i ≠ 0} ℓ_i`. -/
noncomputable def prodTail : MvPolynomial (Fin (s + 1)) K := ∏ i ∈ Finset.univ.erase (0 : Fin (r + 1)), A.formPoly i

theorem prodForm_eq : A.prodForm = A.formPoly 0 * A.prodTail := by
  unfold prodForm prodTail
  exact (Finset.mul_prod_erase Finset.univ A.formPoly (Finset.mem_univ _)).symm

theorem prodTail_mem : A.prodTail ∈ Arrangement.gradedPieces K s r := by
  have := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase (0 : Fin (r + 1))) A.formPoly
    (fun _ => 1) (fun i _ => A.formPoly_isHomogeneous i)
  simpa [prodTail, Finset.card_erase_of_mem] using this

theorem formPoly_zero_pow_mem : A.formPoly 0 ^ (r + 1) ∈
    Arrangement.gradedPieces K s (1 • (r + 1)) := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  simpa using (A.formPoly_isHomogeneous 0).pow (r + 1)

theorem prodTail_pow_mem : A.prodTail ^ (r + 1) ∈
    Arrangement.gradedPieces K s (r • (r + 1)) := by
  have := (MvPolynomial.mem_homogeneousSubmodule _ _).1 A.prodTail_mem
  rw [MvPolynomial.mem_homogeneousSubmodule]
  simpa [mul_comm] using this.pow (r + 1)

/-- `g = ∏ ℓ_i / ℓ_0^{r+1}` in `Γ(U)`, as `h^{r+1}/f^r` (`f = ∏ℓ_i = ℓ_0 h`). -/
noncomputable def gHL : HomogeneousLocalization.Away (Arrangement.gradedPieces K s) A.prodForm :=
  HomogeneousLocalization.Away.mk _ A.prodForm_mem r (A.prodTail ^ (r + 1)) A.prodTail_pow_mem

/-- `ℓ_0^{r+1}/f`, inverse of `gHL`. -/
noncomputable def gInvHL :
    HomogeneousLocalization.Away (Arrangement.gradedPieces K s) A.prodForm :=
  HomogeneousLocalization.Away.mk _ A.prodForm_mem 1 (A.formPoly 0 ^ (r + 1))
    A.formPoly_zero_pow_mem

theorem gHL_mul_gInvHL : A.gHL * A.gInvHL = 1 := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul]
  simp only [gHL, gInvHL, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one,
    Localization.mk_mul]
  rw [← Localization.mk_self (1 : Submonoid.powers A.prodForm), Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_mul, one_mul, mul_one, OneMemClass.coe_one]
  rw [← mul_pow, mul_comm, ← A.prodForm_eq]
  ring

/-- `(K[X]_{(∏ℓ_i)})₀ ≅ Γ(U)`. -/
noncomputable def awayToGamma :
    HomogeneousLocalization.Away (Arrangement.gradedPieces K s) A.prodForm →+* Γ(A.U, ⊤) :=
  ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
    (Arrangement.gradedPieces K s) A.prodForm))).inv ≫ A.isoSpecAway.hom.appTop).hom

/-- On global sections, pulling back along `projMap` and identifying `Γ(Spec R)` with `R` sends the
image of a degree-zero fraction `a` to `projHom a`. -/
theorem ΓSpecIso_projMap_appTop (a : HomogeneousLocalization.Away
    (Arrangement.gradedPieces K s) A.prodForm) :
    (Scheme.ΓSpecIso (.of R)).hom ((A.projMap hx).appTop (A.awayToGamma a)) = A.projHom hx a := by
  have h1 : (A.projMap hx).appTop (A.awayToGamma a) =
      (Spec.map (CommRingCat.ofHom (A.projHom hx))).appTop
        ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
          (Arrangement.gradedPieces K s) A.prodForm))).inv a) := by
    have h2 : ∀ y, A.isoSpecAway.inv.appTop (A.isoSpecAway.hom.appTop y) = y := fun y => by
      have := congrArg (fun f => f.appTop.hom y) A.isoSpecAway.inv_hom_id
      simpa only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.hom_comp,
        RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply] using this
    rw [projMap, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [awayToGamma]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [h2]
  rw [h1]
  have := congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (A.projHom hx))).hom
    ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
      (Arrangement.gradedPieces K s) A.prodForm))).inv a))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [this]
  simp

/-- The unit `g = ∏ ℓ_i / ℓ_0^{r+1}` of `Γ(U)`. -/
noncomputable def gUnit : Γ(A.U, ⊤)ˣ where
  val := A.awayToGamma A.gHL
  inv := A.awayToGamma A.gInvHL
  val_inv := by rw [← map_mul, A.gHL_mul_gInvHL, map_one]
  inv_val := by rw [← map_mul, mul_comm, A.gHL_mul_gInvHL, map_one]

theorem projHom_gHL : A.projHom hx A.gHL * (MvPolynomial.aeval x A.prodForm) ^ r =
    (MvPolynomial.aeval x A.prodTail) ^ (r + 1) := by
  have h1 : algebraMap (HomogeneousLocalization.Away (Arrangement.gradedPieces K s) A.prodForm)
      (Localization.Away A.prodForm) A.gHL *
      algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) (A.prodForm ^ r) =
      algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm)
        (A.prodTail ^ (r + 1)) := by
    have := IsLocalization.mk'_spec (Localization.Away A.prodForm) (A.prodTail ^ (r + 1))
      (⟨A.prodForm ^ r, r, rfl⟩ : Submonoid.powers A.prodForm)
    rw [gHL, HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
      Localization.mk_eq_mk']
    exact this
  have h2 := congrArg (IsLocalization.Away.lift (S := Localization.Away A.prodForm) A.prodForm
    (g := (MvPolynomial.aeval x : MvPolynomial (Fin (s + 1)) K →ₐ[K] R).toRingHom) hx) h1
  rw [map_mul, IsLocalization.Away.lift, IsLocalization.lift_eq, IsLocalization.lift_eq] at h2
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at h2
  exact h2

/-- `p^#(g) · (ℓ_0(x)^m)² = ∏ ℓ_i(x)` when `r + 1 = 2m`. -/
theorem ΓSpecIso_projMap_gUnit {m : ℕ} (hm : r + 1 = 2 * m) :
    (Scheme.ΓSpecIso (.of R)).hom ((A.projMap hx).appTop (A.gUnit : Γ(A.U, ⊤))) *
      (MvPolynomial.aeval x (A.formPoly 0) ^ m) ^ 2 = MvPolynomial.aeval x A.prodForm := by
  have h1 := ΓSpecIso_projMap_appTop A hx A.gHL
  have h2 := A.projHom_gHL hx
  have hf : IsUnit ((MvPolynomial.aeval x A.prodForm) ^ r) := hx.pow r
  have h3 : MvPolynomial.aeval x A.prodForm =
      MvPolynomial.aeval x (A.formPoly 0) * MvPolynomial.aeval x A.prodTail := by
    rw [A.prodForm_eq, map_mul]
  change (Scheme.ΓSpecIso (.of R)).hom ((A.projMap hx).appTop (A.awayToGamma A.gHL)) * _ = _
  rw [h1, ← pow_mul, mul_comm m 2, ← hm]
  refine (hf.mul_left_inj).1 ?_
  calc A.projHom hx A.gHL * MvPolynomial.aeval x (A.formPoly 0) ^ (r + 1) *
        MvPolynomial.aeval x A.prodForm ^ r
      = (A.projHom hx A.gHL * MvPolynomial.aeval x A.prodForm ^ r) *
        MvPolynomial.aeval x (A.formPoly 0) ^ (r + 1) := by ring
    _ = (MvPolynomial.aeval x (A.formPoly 0) * MvPolynomial.aeval x A.prodTail) ^ (r + 1) := by
        rw [h2]; ring
    _ = MvPolynomial.aeval x A.prodForm * MvPolynomial.aeval x A.prodForm ^ r := by
        rw [← h3]; ring



open Limits in
/-- `p : X ⟶ V` is a *trivial* `𝔾_m`-torsor over `V` (structure map `s : V ⟶ Spec k`):
`X ≅ V ×_k 𝔾_m` over `V`. (The Vandermonde arrangement has `Pic V = 0`, so Hilbert 90 would make
every `𝔾_m`-torsor trivial; we instead construct the trivialisation `x ↦ (ℓ₀(x), [x])` directly in
`exists_projectivisation_map`, avoiding étale descent.) -/
def _root_.ChowlaDraft.IsTrivialGmTorsor {k : Type u} [Field k] {X V : Scheme.{u}}
    (s : V ⟶ Spec (.of k)) (p : X ⟶ V) : Prop :=
  ∃ e : X ≅ pullback s (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))),
    e.hom ≫ pullback.fst _ _ = p

/-- The coordinates `x_j` in `K[x][1/∏ℓ_i]`. -/
noncomputable abbrev locCoord (j : Fin (s + 1)) : Localization.Away A.prodForm :=
  algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) (MvPolynomial.X j)

theorem isUnit_locCoord_prodForm :
    IsUnit (MvPolynomial.aeval (R := K) A.locCoord A.prodForm) := by
  have : MvPolynomial.aeval (R := K) A.locCoord A.prodForm =
      algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) A.prodForm := by
    have := congrArg (fun φ => φ A.prodForm)
      (MvPolynomial.aeval_unique (R := K)
        (IsScalarTower.toAlgHom K (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm)))
    exact this.symm
  rw [this]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- The degree-zero part `(K[X]_{∏ℓ_i})₀` of the homogeneous localisation at `∏ℓ_i`, the
coordinate ring of the affine open `U`. -/
abbrev SAway := HomogeneousLocalization.Away (Arrangement.gradedPieces K s) A.prodForm

/-- The `K`-algebra structure on `SAway` through the degree-zero piece of the graded ring. -/
noncomputable instance : Algebra K A.SAway :=
  ((algebraMap (Arrangement.gradedPieces K s 0) A.SAway).comp
    (algebraMap K (Arrangement.gradedPieces K s 0))).toAlgebra

/-- The structure map `U ⟶ Spec K` is `Spec` of the `K`-algebra structure map of `SAway`,
transported along `isoSpecAway`. -/
theorem toSpec_eq : A.toSpec = A.isoSpecAway.hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap K A.SAway)) := by
  have h := Proj.awayι_toSpecZero (Arrangement.gradedPieces K s) A.prodForm A.prodForm_mem
    (Nat.succ_pos r)
  have h2 : A.toSpec = A.ι ≫ Proj.toSpecZero (Arrangement.gradedPieces K s) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (Arrangement.gradedPieces K s 0))) := rfl
  have h3 : A.isoSpecAway.inv ≫ A.ι = Proj.awayι (Arrangement.gradedPieces K s) A.prodForm A.prodForm_mem (Nat.succ_pos r) := rfl
  rw [h2, ← Iso.hom_inv_id_assoc A.isoSpecAway (A.ι ≫ _), ← Category.assoc A.isoSpecAway.inv, h3, ← Category.assoc (Proj.awayι _ _ _ _), h, ← Spec.map_comp]
  rfl


/-- Evaluating a homogeneous polynomial at a scaled point scales by the `d`-th power. -/
theorem aeval_mul_of_isHomogeneous {σ B : Type*} [CommRing B] [Algebra K B]
    {a : MvPolynomial σ K} {d : ℕ} (ha : a.IsHomogeneous d) (c : B) (y : σ → B) :
    MvPolynomial.aeval (fun j => c * y j) a = c ^ d * MvPolynomial.aeval y a := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support ha hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hd]; ring

variable {A} in
theorem val_mk_eq (n : ℕ) (a : MvPolynomial (Fin (s + 1)) K)
    (ha : a ∈ Arrangement.gradedPieces K s (n • (r + 1))) :
    algebraMap A.SAway (Localization.Away A.prodForm)
      (HomogeneousLocalization.Away.mk _ A.prodForm_mem n a ha) =
    algebraMap _ (Localization.Away A.prodForm) a * IsLocalization.Away.invSelf A.prodForm ^ n := by
  rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul, mul_assoc]
  dsimp only
  rw [map_pow, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, one_pow, mul_one]

theorem aeval_locCoord (p : MvPolynomial (Fin (s + 1)) K) :
    MvPolynomial.aeval (R := K) A.locCoord p =
      algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) p :=
  (congrArg (fun φ => φ p)
    (MvPolynomial.aeval_unique (R := K)
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm)))).symm

/-- The inclusion of the degree-zero part into the localisation, as a `K`-algebra map. -/
noncomputable def nuAlg : A.SAway →ₐ[K] Localization.Away A.prodForm :=
  { algebraMap A.SAway (Localization.Away A.prodForm) with
    commutes' := fun c => by
      have hc : algebraMap A.SAway (Localization.Away A.prodForm)
          (HomogeneousLocalization.fromZeroRingHom (Arrangement.gradedPieces K s)
            (Submonoid.powers A.prodForm) (algebraMap K (Arrangement.gradedPieces K s 0) c)) =
          algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm)
            (MvPolynomial.C c) := by
        rw [HomogeneousLocalization.algebraMap_apply]
        change Localization.mk (((algebraMap K (Arrangement.gradedPieces K s 0) c :
          Arrangement.gradedPieces K s 0) : MvPolynomial (Fin (s + 1)) K))
          (1 : Submonoid.powers A.prodForm) = _
        rw [← Localization.mk_one_eq_algebraMap]
        congr 1
      refine hc.trans ?_
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] }

theorem nuAlg_apply (x : A.SAway) :
    A.nuAlg x = algebraMap A.SAway (Localization.Away A.prodForm) x := rfl

theorem nuAlg_injective : Function.Injective A.nuAlg :=
  HomogeneousLocalization.val_injective _

/-- `ξ_j = x_j h / f` in the degree-zero part. -/
noncomputable def xi (j : Fin (s + 1)) : A.SAway :=
  HomogeneousLocalization.Away.mk _ A.prodForm_mem 1 (MvPolynomial.X j * A.prodTail) (by
    have := (MvPolynomial.isHomogeneous_X K j).mul
      ((MvPolynomial.mem_homogeneousSubmodule _ _).1 A.prodTail_mem)
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa [add_comm] using this)

/-- `c = h / f` in the localisation. -/
noncomputable def cLoc : Localization.Away A.prodForm :=
  algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) A.prodTail *
    IsLocalization.Away.invSelf A.prodForm

theorem nuAlg_xi (j : Fin (s + 1)) :
    A.nuAlg (A.xi j) = A.cLoc * algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) (MvPolynomial.X j) := by
  rw [nuAlg_apply, xi, val_mk_eq, cLoc, pow_one, map_mul]; ring

theorem nuAlg_aeval_xi {a : MvPolynomial (Fin (s + 1)) K} {d : ℕ} (ha : a.IsHomogeneous d) :
    A.nuAlg (MvPolynomial.aeval A.xi a) = A.cLoc ^ d *
      algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) a := by
  have := congrArg (fun φ => φ a) (MvPolynomial.comp_aeval (R := K) A.xi A.nuAlg)
  simp only [AlgHom.comp_apply] at this
  rw [this]
  simp only [nuAlg_xi]
  rw [aeval_mul_of_isHomogeneous ha, ← A.aeval_locCoord]

theorem formPoly_zero_mul_cLoc : algebraMap (MvPolynomial (Fin (s + 1)) K)
    (Localization.Away A.prodForm) (A.formPoly 0) * A.cLoc = 1 := by
  rw [cLoc, ← mul_assoc, ← map_mul, ← A.prodForm_eq, IsLocalization.Away.mul_invSelf]

theorem nuAlg_gHL : A.nuAlg A.gHL = A.cLoc ^ (r + 1) *
    algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) A.prodForm := by
  have h := IsLocalization.Away.mul_invSelf (S := Localization.Away A.prodForm) A.prodForm
  rw [nuAlg_apply, gHL, val_mk_eq, cLoc, map_pow]
  linear_combination (-(algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm)
    A.prodTail ^ (r + 1)) * IsLocalization.Away.invSelf A.prodForm ^ r) * h

theorem aeval_xi_prodForm : MvPolynomial.aeval A.xi A.prodForm = A.gHL := by
  refine A.nuAlg_injective ?_
  rw [A.nuAlg_aeval_xi (A.prodForm_mem), nuAlg_gHL]

/-- `T ↦ T` -/
noncomputable def inclL : A.SAway →ₐ[K] A.SAway ⊗[K] LaurentPolynomial K :=
  Algebra.TensorProduct.includeLeft

/-- `1 ⊗ T`. -/
noncomputable def tT : A.SAway ⊗[K] LaurentPolynomial K := 1 ⊗ₜ[K] LaurentPolynomial.T 1

theorem isUnit_tT : IsUnit A.tT := by
  refine isUnit_iff_exists_inv.2 ⟨1 ⊗ₜ[K] LaurentPolynomial.T (-1), ?_⟩
  rw [tT, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add]
  simp [Algebra.TensorProduct.one_def]

/-- The map `x_j ↦ ξ_j ⊗ T`. -/
noncomputable def psi0 : MvPolynomial (Fin (s + 1)) K →ₐ[K] A.SAway ⊗[K] LaurentPolynomial K :=
  MvPolynomial.aeval fun j => A.tT * A.inclL (A.xi j)

theorem psi0_homog {a : MvPolynomial (Fin (s + 1)) K} {d : ℕ} (ha : a.IsHomogeneous d) :
    A.psi0 a = A.tT ^ d * A.inclL (MvPolynomial.aeval A.xi a) := by
  have := congrArg (fun φ => φ a) (MvPolynomial.comp_aeval (R := K) A.xi A.inclL)
  simp only [AlgHom.comp_apply] at this
  rw [psi0, aeval_mul_of_isHomogeneous ha, this]

theorem psi0_prodForm : A.psi0 A.prodForm = A.tT ^ (r + 1) * A.inclL A.gHL := by
  rw [psi0_homog A A.prodForm_mem, aeval_xi_prodForm]

theorem isUnit_psi0_prodForm : IsUnit (A.psi0 A.prodForm) := by
  rw [psi0_prodForm]
  refine (A.isUnit_tT.pow _).mul ?_
  exact isUnit_iff_exists_inv.2 ⟨A.inclL A.gInvHL, by rw [← map_mul, gHL_mul_gInvHL, map_one]⟩

/-- The inverse ring map `K[x][1/f] → Away(f)₀ ⊗ K[T^±]`. -/
noncomputable def psi : Localization.Away A.prodForm →ₐ[K] A.SAway ⊗[K] LaurentPolynomial K :=
  IsLocalization.liftAlgHom (M := Submonoid.powers A.prodForm) (f := A.psi0) (by
    rintro ⟨y, n, rfl⟩
    simpa using A.isUnit_psi0_prodForm.pow n)

theorem psi_algebraMap (p : MvPolynomial (Fin (s + 1)) K) :
    A.psi (algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) p) =
      A.psi0 p :=
  IsLocalization.lift_eq _ _

/-- `ℓ₀` as a unit of the localisation. -/
noncomputable def ell0Unit : (Localization.Away A.prodForm)ˣ where
  val := algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) (A.formPoly 0)
  inv := A.cLoc
  val_inv := A.formPoly_zero_mul_cLoc
  inv_val := by rw [mul_comm]; exact A.formPoly_zero_mul_cLoc

/-- `T ↦ ℓ₀`. -/
noncomputable def lalg : LaurentPolynomial K →ₐ[K] Localization.Away A.prodForm :=
  { LaurentPolynomial.eval₂ (algebraMap K (Localization.Away A.prodForm)) A.ell0Unit with
    commutes' := fun c => by
      simp [LaurentPolynomial.algebraMap_apply] }

/-- The map `Away(f)₀ ⊗ K[T^±] → K[x][1/f]`. -/
noncomputable def phi : A.SAway ⊗[K] LaurentPolynomial K →ₐ[K] Localization.Away A.prodForm :=
  Algebra.TensorProduct.lift A.nuAlg A.lalg (fun _ _ => Commute.all _ _)

theorem phi_inclL (x : A.SAway) : A.phi (A.inclL x) = A.nuAlg x := by
  simp [phi, inclL]

theorem phi_tT : A.phi A.tT = algebraMap (MvPolynomial (Fin (s + 1)) K)
    (Localization.Away A.prodForm) (A.formPoly 0) := by
  simp [phi, tT, lalg, ell0Unit]

theorem phi_psi (x : Localization.Away A.prodForm) : A.phi (A.psi x) = x := by
  have h : (A.phi.comp A.psi).comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin (s + 1)) K)
      (Localization.Away A.prodForm)) = (AlgHom.id K (Localization.Away A.prodForm)).comp
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin (s + 1)) K)
      (Localization.Away A.prodForm)) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    show A.phi (A.psi (algebraMap _ _ (MvPolynomial.X j))) = algebraMap _ _ (MvPolynomial.X j)
    rw [psi_algebraMap, psi0, MvPolynomial.aeval_X, map_mul, phi_tT, phi_inclL, nuAlg_xi]
    linear_combination (algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm)
      (MvPolynomial.X j)) * A.formPoly_zero_mul_cLoc
  have h2 : (A.phi.comp A.psi : Localization.Away A.prodForm →+* _) = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers A.prodForm)
      (RingHom.ext fun p => AlgHom.congr_fun h p)
  exact RingHom.congr_fun h2 x

theorem psi_nuAlg_mk (n : ℕ) (a : MvPolynomial (Fin (s + 1)) K)
    (ha : a ∈ Arrangement.gradedPieces K s (n • (r + 1))) :
    A.psi (A.nuAlg (HomogeneousLocalization.Away.mk _ A.prodForm_mem n a ha)) =
      A.inclL (HomogeneousLocalization.Away.mk _ A.prodForm_mem n a ha) := by
  set x := HomogeneousLocalization.Away.mk _ A.prodForm_mem n a ha with hx
  have hiv := IsLocalization.Away.mul_invSelf (S := Localization.Away A.prodForm) A.prodForm
  have h1 : A.nuAlg x * algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm)
      A.prodForm ^ n = algebraMap (MvPolynomial (Fin (s + 1)) K)
        (Localization.Away A.prodForm) a := by
    rw [nuAlg_apply, hx, val_mk_eq, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
      hiv, one_pow, mul_one]
  have h2 : A.psi (A.nuAlg x) * A.psi0 A.prodForm ^ n = A.psi0 a := by
    rw [← psi_algebraMap A a, ← h1, map_mul, map_pow, psi_algebraMap]
  have hhom : a.IsHomogeneous (n • (r + 1)) := (MvPolynomial.mem_homogeneousSubmodule _ _).1 ha
  have hS : x * A.gHL ^ n = MvPolynomial.aeval A.xi a := by
    refine A.nuAlg_injective ?_
    rw [map_mul, map_pow, nuAlg_aeval_xi A hhom, nuAlg_gHL, hx, nuAlg_apply, val_mk_eq, smul_eq_mul,
      mul_comm n, pow_mul, mul_pow]
    have hn : (IsLocalization.Away.invSelf A.prodForm * algebraMap (MvPolynomial (Fin (s + 1)) K)
        (Localization.Away A.prodForm) A.prodForm) ^ n = 1 := by rw [mul_comm, hiv, one_pow]
    linear_combination (algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) a
      * A.cLoc ^ n * A.cLoc ^ (n * r)) * hn
  have h3 : A.inclL x * A.psi0 A.prodForm ^ n = A.psi0 a := by
    rw [psi0_homog A hhom, psi0_prodForm, ← hS, map_mul, map_pow, smul_eq_mul]
    ring
  exact ((A.isUnit_psi0_prodForm.pow n).mul_left_inj).1 (h2.trans h3.symm)

theorem psi_nuAlg (x : A.SAway) : A.psi (A.nuAlg x) = A.inclL x := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ A.prodForm_mem x
  exact psi_nuAlg_mk A n a ha

theorem psi_phi (y : A.SAway ⊗[K] LaurentPolynomial K) : A.psi (A.phi y) = y := by
  have h : A.psi.comp A.phi = AlgHom.id K _ := by
    refine Algebra.TensorProduct.ext ?_ ?_
    · refine AlgHom.ext fun x => ?_
      show A.psi (A.phi (A.inclL x)) = A.inclL x
      rw [phi_inclL, psi_nuAlg]
    · have hX : A.psi (A.phi A.tT) = A.tT := by
        rw [phi_tT, psi_algebraMap, psi0_homog A (A.formPoly_isHomogeneous 0)]
        have : MvPolynomial.aeval A.xi (A.formPoly 0) = 1 := by
          refine A.nuAlg_injective ?_
          rw [nuAlg_aeval_xi A (A.formPoly_isHomogeneous 0), pow_one, map_one, mul_comm]
          exact A.formPoly_zero_mul_cLoc
        rw [this, map_one, mul_one, pow_one]
      have h1 : ((A.psi.comp A.phi).comp Algebra.TensorProduct.includeRight).comp
          (Polynomial.toLaurentAlg (R := K)) =
          ((AlgHom.id K (A.SAway ⊗[K] LaurentPolynomial K)).comp
            Algebra.TensorProduct.includeRight).comp
          (Polynomial.toLaurentAlg (R := K)) := by
        refine Polynomial.algHom_ext ?_
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Polynomial.toLaurentAlg_apply,
          Polynomial.toLaurent_X]
        exact hX
      have h2 := IsLocalization.ringHom_ext (S := LaurentPolynomial K)
        (Submonoid.powers (Polynomial.X : Polynomial K))
        (j := ((A.psi.comp A.phi).comp Algebra.TensorProduct.includeRight).toRingHom)
        (k := ((AlgHom.id K (A.SAway ⊗[K] LaurentPolynomial K)).comp
            Algebra.TensorProduct.includeRight).toRingHom)
        (RingHom.ext fun p => by
          have := AlgHom.congr_fun h1 p
          simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using this)
      exact AlgHom.ext fun l => RingHom.congr_fun h2 l
  exact AlgHom.congr_fun h y

theorem projHom_eq_algebraMap : (A.projHom A.isUnit_locCoord_prodForm) = algebraMap A.SAway (Localization.Away A.prodForm) := by
  have h : (IsLocalization.Away.lift (S := Localization.Away A.prodForm) A.prodForm
    (g := (MvPolynomial.aeval A.locCoord : MvPolynomial (Fin (s + 1)) K →ₐ[K] _).toRingHom)
      A.isUnit_locCoord_prodForm) = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers A.prodForm) ?_
    rw [IsLocalization.Away.lift, IsLocalization.lift_comp]
    ext x
    · simp
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    · simp
  rw [projHom, h]; rfl

/-- Ring-level trivialisation: `(K[x]_f)₀ ⊗ K[T^±] ≃+* K[x][1/f]` (`T ↦ ℓ₀`), restricting to the
canonical map on `SAway`. -/
theorem exists_ringEquiv :
    ∃ Φ : (A.SAway ⊗[K] LaurentPolynomial K) ≃+* Localization.Away A.prodForm,
      ∀ x : A.SAway, Φ (Algebra.TensorProduct.includeLeftRingHom x) =
        algebraMap A.SAway (Localization.Away A.prodForm) x :=
  ⟨(AlgEquiv.ofAlgHom A.phi A.psi (AlgHom.ext A.phi_psi) (AlgHom.ext A.psi_phi)).toRingEquiv,
    fun x => A.phi_inclL x⟩

/-- Trivialisation of the `𝔾_m`-torsor `Spec K[x][1/∏ℓ_i] → U`:
`Spec K[x][1/f] ≅ U ×_K 𝔾_m`, `x ↦ ([x], ℓ_0(x))`, compatible with the projection to `U`.
Ring-level: `Away(f)_0 ⊗ K[T^±] ≅ K[x][1/f]`, `T ↦ ℓ_0`, `x_j ↦ T·(x_j h/f)` (`h = ∏_{i≠0}ℓ_i`). -/
theorem exists_trivialisation :
    ∃ e : Spec (.of (Localization.Away A.prodForm)) ≅
        pullback A.toSpec
          (Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K)))),
      e.hom ≫ pullback.fst _ _ = A.projMap A.isUnit_locCoord_prodForm := by
  obtain ⟨Φ, hΦ⟩ := A.exists_ringEquiv
  let g := Spec.map (CommRingCat.ofHom (algebraMap K (LaurentPolynomial K)))
  let f : pullback (Spec.map (CommRingCat.ofHom (algebraMap K A.SAway))) g ⟶ pullback A.toSpec g :=
    pullback.map _ _ _ _ A.isoSpecAway.inv (𝟙 _) (𝟙 _)
      (by rw [A.toSpec_eq]; simp) (by simp)
  let f' : pullback A.toSpec g ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap K A.SAway))) g :=
    pullback.map _ _ _ _ A.isoSpecAway.hom (𝟙 _) (𝟙 _)
      (by rw [A.toSpec_eq]; simp) (by simp)
  have hff : f ≫ f' = 𝟙 _ := by
    refine pullback.hom_ext (by simp [f, f']) (by simp [f, f'])
  have hff' : f' ≫ f = 𝟙 _ := by
    refine pullback.hom_ext (by simp [f, f']) (by simp [f, f'])
  let eΦ : Spec (.of (Localization.Away A.prodForm)) ≅
      Spec (.of (A.SAway ⊗[K] LaurentPolynomial K)) :=
    { hom := Spec.map (CommRingCat.ofHom (Φ : _ →+* _))
      inv := Spec.map (CommRingCat.ofHom (Φ.symm : _ →+* _))
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; exact CommRingCat.hom_ext (RingHom.ext fun x => by simp)
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]; congr 1; exact CommRingCat.hom_ext (RingHom.ext fun x => by simp) }
  refine ⟨eΦ ≪≫ (pullbackSpecIso K A.SAway (LaurentPolynomial K)).symm ≪≫
    ⟨f, f', hff, hff'⟩, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have : f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ A.isoSpecAway.inv := by simp [f]
  rw [this, pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp_assoc, GenPosArrangement.projMap]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
  simpa [projHom_eq_algebraMap] using hΦ x

/-! ### The valuation argument for `oddAlong_gUnit` -/

section OddValuation

/-- Parity of the `π`-adic valuation: `T^{r+1} F^{2n+p} = S² H π^p F^r` is impossible if `r + 1` is
even, `F = π F'` with `π ∤ F'`, `π ∤ H`. -/
lemma false_of_valuation_parity {P : Type*} [CommRing P] [IsDomain P] [UniqueFactorizationMonoid P]
    {π Fi T S H : P} (hπ : Prime π) (hFi : ¬ π ∣ Fi) (hH : ¬ π ∣ H)
    (hT : T ≠ 0) (hFi0 : Fi ≠ 0) {r n p : ℕ} (hr : Even (r + 1))
    (h : T ^ (r + 1) * (π * Fi) ^ (2 * n + p) = S ^ 2 * H * π ^ p * (π * Fi) ^ r) : False := by
  have hπ0 := hπ.ne_zero
  have hH0 : H ≠ 0 := fun h0 => hH (h0 ▸ dvd_zero π)
  have hS0 : S ≠ 0 := by
    rintro rfl
    have : T ^ (r + 1) * (π * Fi) ^ (2 * n + p) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hT) (pow_ne_zero _ (mul_ne_zero hπ0 hFi0))
    exact this (by rw [h]; simp)
  have hF : emultiplicity π (π * Fi) = 1 := by
    rw [emultiplicity_mul hπ, emultiplicity_eq_zero.2 hFi, add_zero]
    exact (FiniteMultiplicity.of_prime_left hπ hπ0).emultiplicity_self
  have hπ1 : emultiplicity π π = 1 := (FiniteMultiplicity.of_prime_left hπ hπ0).emultiplicity_self
  have hHe : emultiplicity π H = 0 := emultiplicity_eq_zero.2 hH
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℕ∞) = emultiplicity π T :=
    ENat.ne_top_iff_exists.1 (finiteMultiplicity_iff_emultiplicity_ne_top.1
      (FiniteMultiplicity.of_prime_left hπ hT))
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℕ∞) = emultiplicity π S :=
    ENat.ne_top_iff_exists.1 (finiteMultiplicity_iff_emultiplicity_ne_top.1
      (FiniteMultiplicity.of_prime_left hπ hS0))
  have h2 := congrArg (emultiplicity π) h
  simp only [emultiplicity_mul hπ, emultiplicity_pow hπ, hπ1, hHe, emultiplicity_eq_zero.2 hFi, ← ha, ← hb] at h2
  have h3 : (r + 1) * a + (2 * n + p) = 2 * b + p + r := by
    have : ((r + 1 : ℕ) : ℕ∞) * a + ((2 * n + p : ℕ) : ℕ∞) = (2 : ℕ) * b + (p : ℕ) + (r : ℕ) := by
      simpa using h2
    exact_mod_cast this
  obtain ⟨c, hc⟩ := Even.mul_right hr a
  generalize (r + 1) * a = u at h3 hc
  obtain ⟨m, hm⟩ := hr
  omega

end OddValuation

lemma coeff_single_formPoly (i : Fin (r + 1)) (j : Fin (s + 1)) :
    (A.formPoly i).coeff (Finsupp.single j 1) = A.form i j := by
  simp [formPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X',
    Finsupp.single_left_inj]

/-- Each linear form `ℓ_i` is a prime element of `K[x]` (it is the image of a coordinate `X_j`
under a linear change of variables). -/
lemma prime_formPoly (i : Fin (r + 1)) : Prime (A.formPoly i) := by
  have hne : A.form i ≠ 0 := by
    have := (A.genPos {i} (by simp)).ne_zero ⟨i, by simp⟩
    simpa using this
  have hli : LinearIndependent K (fun _ : Fin 1 => A.form i) :=
    LinearIndependent.of_subsingleton (0 : Fin 1) hne
  obtain ⟨b, hb⟩ := ChartIso.exists_basis_extending (n := s) (m := 0) (Nat.zero_le s)
    (fun _ : Fin 1 => A.form i) hli
  set j0 : Fin (s + 1) := Fin.castLE (by omega : 0 + 1 ≤ s + 1) (0 : Fin (0 + 1)) with hj0
  have hb0 : b j0 = A.form i := hb 0
  let L : (Fin (s + 1) → K) →ₗ[K] (Fin (s + 1) → K) := (b.equivFun.symm : (Fin (s + 1) → K) ≃ₗ[K] _).toLinearMap
  let L' : (Fin (s + 1) → K) →ₗ[K] (Fin (s + 1) → K) := (b.equivFun : _ ≃ₗ[K] (Fin (s + 1) → K)).toLinearMap
  have h1 : (ChartIso.linSubst L).comp (ChartIso.linSubst L') = AlgHom.id K _ := by
    rw [ChartIso.linSubst_comp, ← ChartIso.linSubst_id]
    congr 1
    ext v : 1
    simp [L, L']
  have h2 : (ChartIso.linSubst L').comp (ChartIso.linSubst L) = AlgHom.id K _ := by
    rw [ChartIso.linSubst_comp, ← ChartIso.linSubst_id]
    congr 1
    ext v : 1
    simp [L, L']
  let σ : MvPolynomial (Fin (s + 1)) K ≃ₐ[K] MvPolynomial (Fin (s + 1)) K :=
    AlgEquiv.ofAlgHom (ChartIso.linSubst L) (ChartIso.linSubst L') h1 h2
  have hσ : σ (MvPolynomial.X j0) = A.formPoly i := by
    change ChartIso.linSubst L _ = _
    rw [ChartIso.linSubst_X]
    have : L (Pi.single j0 1) = b j0 := by simp [L]
    rw [this, hb0]; rfl
  rw [← hσ]
  exact (MulEquiv.prime_iff σ).2 MvPolynomial.X_prime

/-- Two distinct linear forms of the arrangement are not proportional (`1 ≤ s`). -/
lemma not_formPoly_dvd (hs : 1 ≤ s) {i k : Fin (r + 1)} (hik : k ≠ i) :
    ¬ A.formPoly i ∣ A.formPoly k := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact A.formPoly_ne_zero k (by simpa using hq)
  have hdeg : ∀ j, (A.formPoly j).totalDegree = 1 := fun j =>
    (A.formPoly_isHomogeneous j).totalDegree (A.formPoly_ne_zero j)
  have h1 := congrArg MvPolynomial.totalDegree hq
  rw [MvPolynomial.totalDegree_mul_of_isDomain (A.formPoly_ne_zero i) hq0, hdeg, hdeg] at h1
  have h2 : q.totalDegree = 0 := by omega
  obtain ⟨c, rfl⟩ : ∃ c, q = MvPolynomial.C c := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h2⟩
  have hform : A.form k = c • A.form i := by
    ext j
    have := congrArg (fun p : MvPolynomial _ _ => p.coeff (Finsupp.single j 1)) hq
    rw [mul_comm, MvPolynomial.coeff_C_mul, A.coeff_single_formPoly, A.coeff_single_formPoly] at this
    simp [this, mul_comm]
  have hind := A.genPos {i, k} (by have := Finset.card_le_two (a := i) (b := k); omega)
  have hpair : LinearIndependent K ![A.form i, A.form k] := by
    have := hind.comp (![⟨i, by simp⟩, ⟨k, by simp⟩] :
      Fin 2 → ({i, k} : Finset (Fin (r + 1)))) (by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [Subtype.ext_iff] at hab ⊢ <;>
          first | exact absurd hab hik | exact absurd hab.symm hik)
    convert this using 1
    ext m
    fin_cases m <;> rfl
  rw [LinearIndependent.pair_iff] at hpair
  have := hpair c (-1) (by rw [hform]; simp)
  simp at this

lemma not_formPoly_dvd_prodErase (hs : 1 ≤ s) (i : Fin (r + 1)) :
    ¬ A.formPoly i ∣ ∏ k ∈ Finset.univ.erase i, A.formPoly k := by
  intro h
  obtain ⟨k, hk, hdvd⟩ := ((A.prime_formPoly i).dvd_finset_prod_iff _).1 h
  exact A.not_formPoly_dvd hs (Finset.ne_of_mem_erase hk) hdvd

/-- `(K[x]_f)₀ ≃+* Γ(D₊(f))` for `f` homogeneous of positive degree. -/
noncomputable def awayGammaEquiv {m : ℕ} (f : MvPolynomial (Fin (s + 1)) K)
    (hf : f ∈ Arrangement.gradedPieces K s m) (hm : 0 < m) :
    HomogeneousLocalization.Away (Arrangement.gradedPieces K s) f ≃+*
      Γ((Proj.basicOpen (Arrangement.gradedPieces K s) f).toScheme, ⊤) :=
  ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (Arrangement.gradedPieces K s) f))).symm
    ≪≫ Scheme.Γ.mapIso (Proj.basicOpenIsoSpec (Arrangement.gradedPieces K s) f hf hm).op
    ).commRingCatIsoToRingEquiv

lemma awayGammaEquiv_apply {m : ℕ} (f : MvPolynomial (Fin (s + 1)) K)
    (hf : f ∈ Arrangement.gradedPieces K s m) (hm : 0 < m)
    (a : HomogeneousLocalization.Away (Arrangement.gradedPieces K s) f) :
    awayGammaEquiv f hf hm a = (Proj.basicOpenIsoSpec (Arrangement.gradedPieces K s) f hf hm).hom.appTop
      ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (Arrangement.gradedPieces K s) f))).inv a)
    := rfl

/-- Description of `awayToGamma` through `awayGammaEquiv`. -/
lemma awayToGamma_eq (a : HomogeneousLocalization.Away (Arrangement.gradedPieces K s) A.prodForm) :
    A.awayToGamma a = awayGammaEquiv A.prodForm A.prodForm_mem (Nat.succ_pos r) a := rfl

/-- Naturality of `awayGammaEquiv` for the inclusion `D₊(fg) ⊂ D₊(f)`. -/
lemma homOfLE_appTop_awayGammaEquiv {m m' : ℕ} {f g x : MvPolynomial (Fin (s + 1)) K}
    (hf : f ∈ Arrangement.gradedPieces K s m) (hm : 0 < m)
    (hg : g ∈ Arrangement.gradedPieces K s m') (hx : x = f * g) (hxm : x ∈ Arrangement.gradedPieces K s (m + m'))
    (hxm0 : 0 < m + m')
    (a : HomogeneousLocalization.Away (Arrangement.gradedPieces K s) f) :
    (Scheme.homOfLE (Proj (Arrangement.gradedPieces K s))
        (Proj.basicOpen_mono _ _ _ ⟨_, hx⟩ : Proj.basicOpen (Arrangement.gradedPieces K s) x ≤
          Proj.basicOpen (Arrangement.gradedPieces K s) f)).appTop (awayGammaEquiv f hf hm a) =
      awayGammaEquiv x hxm hxm0 (HomogeneousLocalization.awayMap (Arrangement.gradedPieces K s) hg hx a) := by
  have key := Proj.basicOpenToSpec_SpecMap_awayMap (Arrangement.gradedPieces K s) hg hx
  rw [awayGammaEquiv_apply, awayGammaEquiv_apply]
  simp only [Proj.basicOpenIsoSpec_hom]
  have h1 := congrArg (fun F => F.appTop.hom
    ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (Arrangement.gradedPieces K s) f))).inv a)) key
  simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h1
  rw [← h1]
  congr 1
  have := congr($(Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (HomogeneousLocalization.awayMap (Arrangement.gradedPieces K s) hg hx))).hom
    ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (Arrangement.gradedPieces K s) f))).inv a))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away
    (Arrangement.gradedPieces K s) x))).hom).1 ?_
  rw [this]
  simp

lemma away_mul_eq_one {f : MvPolynomial (Fin (s + 1)) K} {d : ℕ}
    (hf : f ∈ Arrangement.gradedPieces K s d) (hf0 : f ≠ 0) {p q : ℕ}
    {H H' : MvPolynomial (Fin (s + 1)) K} (hH : H ∈ Arrangement.gradedPieces K s (p • d))
    (hH' : H' ∈ Arrangement.gradedPieces K s (q • d))
    (h : HomogeneousLocalization.Away.mk (Arrangement.gradedPieces K s) hf p H hH *
      HomogeneousLocalization.Away.mk (Arrangement.gradedPieces K s) hf q H' hH' = 1) :
    H * H' = f ^ p * f ^ q := by
  have h1 := congrArg HomogeneousLocalization.val h
  simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.val_one, Localization.mk_mul] at h1
  rw [← Localization.mk_self (1 : Submonoid.powers f), Localization.mk_eq_mk_iff,
    Localization.r_iff_exists] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨n, hn⟩ := c.2
  have hc0 : (c : MvPolynomial (Fin (s + 1)) K) ≠ 0 := by
    rw [← hn]; exact pow_ne_zero _ hf0
  have := mul_left_cancel₀ hc0 hc
  simpa [mul_comm, mul_left_comm, mul_assoc] using this

/-- **(Odd valuation.)** For `1 ≤ s` and `r + 1` even, the unit `g = ∏ℓ_i/ℓ_0^{r+1}` is odd along
every `H_i`: at the prime `ℓ_i` of the UFD `K[x]` its valuation is odd (`1 - (r+1)[i = 0]`),
while that of `σ² h` is even for `h` a unit of `U_i'`. -/
theorem oddAlong_gUnit (hs : 1 ≤ s) (hr : Even (r + 1)) (i : Fin (r + 1)) :
    A.OddAlong A.gUnit i := by
  classical
  rintro ⟨σ, h, hg⟩
  set Fi : MvPolynomial (Fin (s + 1)) K := ∏ k ∈ Finset.univ.erase i, A.formPoly k with hFi
  have hrpos : 0 < r := by have := A.le_r; omega
  have hFi_mem : Fi ∈ Arrangement.gradedPieces K s r := by
    have := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i) A.formPoly (fun _ => 1)
      (fun k _ => A.formPoly_isHomogeneous k)
    simpa [hFi, Finset.card_erase_of_mem] using this
  have hFi0 : Fi ≠ 0 := A.prod_formPoly_ne_zero _
  have hx : A.prodForm = Fi * A.formPoly i := by
    unfold prodForm
    rw [mul_comm]
    exact (Finset.mul_prod_erase Finset.univ A.formPoly (Finset.mem_univ i)).symm
  have hπ1 : A.formPoly i ∈ Arrangement.gradedPieces K s 1 := by
    have := A.formPoly_isHomogeneous i
    simpa [Arrangement.gradedPieces] using this
  let e := awayGammaEquiv Fi hFi_mem hrpos
  let h' := e.symm (h.val : Γ((Proj.basicOpen (Arrangement.gradedPieces K s) Fi).toScheme, ⊤))
  have hinc : (A.incl i).appTop (h : Γ((A.opensWithout i).toScheme, ⊤)) =
      A.awayToGamma (HomogeneousLocalization.awayMap (Arrangement.gradedPieces K s) hπ1 hx h') := by
    rw [A.awayToGamma_eq, ← homOfLE_appTop_awayGammaEquiv hFi_mem hrpos hπ1 hx A.prodForm_mem
      (Nat.succ_pos r)]
    rw [show awayGammaEquiv Fi hFi_mem hrpos h' = h.val from e.apply_symm_apply _]
    rfl
  obtain ⟨σ', hσ'⟩ : ∃ σ', A.awayToGamma σ' = σ := by
    refine ⟨(awayGammaEquiv A.prodForm A.prodForm_mem (Nat.succ_pos r)).symm
      (σ : Γ((Proj.basicOpen (Arrangement.gradedPieces K s) A.prodForm).toScheme, ⊤)), ?_⟩
    rw [A.awayToGamma_eq]
    exact (awayGammaEquiv A.prodForm A.prodForm_mem (Nat.succ_pos r)).apply_symm_apply _
  have hmain : A.gHL = σ' ^ 2 * HomogeneousLocalization.awayMap (Arrangement.gradedPieces K s)
      hπ1 hx h' := by
    have h1 : A.awayToGamma A.gHL = A.awayToGamma (σ' ^ 2 * HomogeneousLocalization.awayMap
        (Arrangement.gradedPieces K s) hπ1 hx h') := by
      rw [map_mul, map_pow, hσ', ← hinc]
      exact hg
    rw [A.awayToGamma_eq, A.awayToGamma_eq] at h1
    exact (awayGammaEquiv A.prodForm A.prodForm_mem (Nat.succ_pos r)).injective h1
  obtain ⟨u, hu⟩ : IsUnit h' := h.isUnit.map e.symm
  obtain ⟨n, S, hS, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (Arrangement.gradedPieces K s) A.prodForm_mem σ'
  obtain ⟨p, H, hH, hHeq⟩ := HomogeneousLocalization.Away.mk_surjective (Arrangement.gradedPieces K s) hFi_mem h'
  obtain ⟨q, H', hH', hH'eq⟩ := HomogeneousLocalization.Away.mk_surjective (Arrangement.gradedPieces K s) hFi_mem
    ((u⁻¹ : (HomogeneousLocalization.Away (Arrangement.gradedPieces K s) Fi)ˣ) :
      HomogeneousLocalization.Away (Arrangement.gradedPieces K s) Fi)
  have hHH : H * H' = Fi ^ p * Fi ^ q := by
    refine away_mul_eq_one hFi_mem hFi0 hH hH' ?_
    rw [hHeq, hH'eq, ← hu]
    exact u.mul_inv
  have hπ := A.prime_formPoly i
  have hndvdH : ¬ A.formPoly i ∣ H := by
    intro hd
    have : A.formPoly i ∣ Fi ^ (p + q) := by
      rw [pow_add, ← hHH]; exact dvd_mul_of_dvd_left hd _
    exact A.not_formPoly_dvd_prodErase hs i (hπ.dvd_of_dvd_pow this)
  -- the polynomial identity
  rw [← hHeq] at hmain
  have h1 := congrArg HomogeneousLocalization.val hmain
  simp only [gHL, HomogeneousLocalization.awayMap_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.val_mul, pow_two, Localization.mk_mul] at h1
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h1
  obtain ⟨c, hc⟩ := h1
  obtain ⟨m, hm⟩ := c.2
  have hf0 : A.prodForm ≠ 0 := A.prod_formPoly_ne_zero _
  have hc0 : (c : MvPolynomial (Fin (s + 1)) K) ≠ 0 := by
    rw [← hm]; exact pow_ne_zero _ hf0
  have hc' := mul_left_cancel₀ hc0 hc
  simp only [Submonoid.coe_mul] at hc'
  refine false_of_valuation_parity (n := n) (p := p) (r := r) (T := A.prodTail) (S := S) (H := H)
    hπ ?_ hndvdH (A.prod_formPoly_ne_zero _) hFi0 hr ?_
  · exact A.not_formPoly_dvd_prodErase hs i
  · have hx' : A.prodForm = A.formPoly i * Fi := by rw [hx, mul_comm]
    rw [← hx']
    linear_combination hc'

/-- If `char K ≠ 2` then `2` is a unit in `Γ(U)`. -/
theorem isUnit_two_gamma (hk : ringChar K ≠ 2) : IsUnit (2 : Γ(A.U, ⊤)) := by
  have h : IsUnit (2 : K) := (Ring.two_ne_zero hk).isUnit
  have := h.map ((Scheme.ΓSpecIso (.of K)).inv ≫ A.toSpec.appTop).hom
  rwa [map_ofNat] at this

/-- **Projectivisation** for an arbitrary general-position arrangement `A` with `r + 1 = 2m` and
`1 ≤ s`: the map `p : Spec K[x][1/∏ℓ_i] ⟶ U`, `x ↦ [x]`, a trivial `𝔾_m`-torsor, the unit
`g = ∏ℓ_i/ℓ_0^{r+1}` of `Γ(U)` (odd along every `H_i`) and `p^#(g) · u² = ∏ℓ_i`. -/
theorem exists_projectivisation_general (hs : 1 ≤ s) (hk : ringChar K ≠ 2) {m : ℕ}
    (hm : r + 1 = 2 * m) :
    ∃ (p : Spec (.of (Localization.Away A.prodForm)) ⟶ A.U) (g : Γ(A.U, ⊤)ˣ)
      (u : (Localization.Away A.prodForm)ˣ),
      p ≫ A.toSpec = Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away A.prodForm))) ∧
      IsTrivialGmTorsor (k := K) A.toSpec p ∧
      IsUnit (2 : Γ(A.U, ⊤)) ∧ (∀ i, A.OddAlong g i) ∧
      (Scheme.ΓSpecIso (.of (Localization.Away A.prodForm))).hom (p.appTop (g : Γ(A.U, ⊤))) *
        (u : Localization.Away A.prodForm) ^ 2 =
      algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) A.prodForm := by
  have hx := A.isUnit_locCoord_prodForm
  have key := A.ΓSpecIso_projMap_gUnit hx hm
  have hF : (MvPolynomial.aeval (R := K) A.locCoord A.prodForm) =
      algebraMap (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm) A.prodForm :=
    congrArg (fun φ => φ A.prodForm)
      (MvPolynomial.aeval_unique (R := K)
        (IsScalarTower.toAlgHom K (MvPolynomial (Fin (s + 1)) K) (Localization.Away A.prodForm))).symm
  have hu : IsUnit (MvPolynomial.aeval A.locCoord (A.formPoly 0) ^ m) := by
    have h3 : MvPolynomial.aeval (R := K) A.locCoord A.prodForm =
        MvPolynomial.aeval A.locCoord (A.formPoly 0) * MvPolynomial.aeval A.locCoord A.prodTail := by
      rw [← map_mul, ← A.prodForm_eq]
    exact (isUnit_of_mul_isUnit_left (h3 ▸ hx)).pow m
  obtain ⟨e, he⟩ := A.exists_trivialisation
  refine ⟨A.projMap hx, A.gUnit, hu.unit, A.projMap_toSpec hx, ⟨e, he⟩,
    A.isUnit_two_gamma hk, fun i => A.oddAlong_gUnit hs ⟨m, by omega⟩ i, ?_⟩
  rw [← hF]
  simpa [pow_two, ← pow_mul] using key

end GenPosArrangement
end ChowlaDraft
