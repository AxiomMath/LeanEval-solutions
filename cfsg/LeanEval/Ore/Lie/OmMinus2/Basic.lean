module

public import CFSG.Open.StatedDefs
public import CFSG.LieType.Universal.Spin.Forms
public import CFSG.RankThree.OrthogonalInvolutions.Dickson
public import CFSG.ClassicalGroups.Orthogonal.Matrix

/-!
# Ω⁻_{2m+2}(2): the permutation action on singular points

Over `ZMod 2` with `b = c = 1`.  `Orth m` is the orthogonal group of the corpus quadratic form
`qs2 m` (with `⇑(qs2 m) = Q2 m`); for an enumeration `pts : Fin n → V m` of the nonzero singular
vectors, `PtsData.rho : Orth m →* Perm (Fin n)` is the permutation action.  It is injective as soon
as the singular vectors span.
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

open Matrix TauCeti QuadraticMap

/-- Index type `Fin m ⊕ Fin m ⊕ Fin 2` of the standard basis of the minus-type orthogonal space: `m` hyperbolic pairs plus a two-dimensional anisotropic part. -/
abbrev Idx (m : ℕ) := Fin m ⊕ Fin m ⊕ Fin 2

/-- The `2m+2`-dimensional vector space over `𝔽₂` carrying the minus-type quadratic form. -/
abbrev V (m : ℕ) := Idx m → ZMod 2

/-- The minus-type quadratic form over `𝔽₂` (`b = c = 1`). -/
@[expose] def Q2 (m : ℕ) (v : V m) : ZMod 2 := CFSG.MatrixModel.minusQuadCore m (ZMod 2) 1 1 v

/-- The corpus quadratic form. -/
noncomputable abbrev qs2 (m : ℕ) : QuadraticForm (ZMod 2) (V m) :=
  CFSG.LieType.Universal.Spin.quadMinus (m + 1) (ZMod 2) 1 1

theorem qs2_apply (m : ℕ) (v : V m) : qs2 m v = Q2 m v :=
  (CFSG.LieType.Universal.Spin.quadMinus_apply _ _ _ _ _).trans rfl

theorem qs2_coe (m : ℕ) : ⇑(qs2 m) = Q2 m := funext (qs2_apply m)

/-- The orthogonal group of `Q2 m` as linear equivalences. -/
noncomputable abbrev Orth (m : ℕ) : Subgroup (V m ≃ₗ[ZMod 2] V m) := orthogonalGroup (qs2 m)

theorem Q2_orth {m : ℕ} (g : Orth m) (v : V m) : Q2 m (g.1 v) = Q2 m v := by
  rw [← qs2_apply, ← qs2_apply]
  exact mem_orthogonalGroup_iff.1 g.2 v

/-- An enumeration of the nonzero singular vectors. -/
structure PtsData (m n : ℕ) where
  pts : Fin n → V m
  inj : Function.Injective pts
  sing : ∀ i, Q2 m (pts i) = 0 ∧ pts i ≠ 0
  cover : ∀ v, Q2 m v = 0 → v ≠ 0 → ∃ i, pts i = v

namespace PtsData

variable {m n : ℕ} (P : PtsData m n)

theorem exists_act (g : Orth m) (i : Fin n) : ∃ j, P.pts j = g.1 (P.pts i) := by
  apply P.cover
  · rw [Q2_orth]; exact (P.sing i).1
  · intro h
    apply (P.sing i).2
    exact (g.1.map_eq_zero_iff).1 h

/-- The image of a point under an isometry. -/
@[expose] noncomputable def act (g : Orth m) (i : Fin n) : Fin n := (P.exists_act g i).choose

theorem pts_act (g : Orth m) (i : Fin n) : P.pts (P.act g i) = g.1 (P.pts i) :=
  (P.exists_act g i).choose_spec

theorem act_mul (g h : Orth m) (i : Fin n) : P.act (g * h) i = P.act g (P.act h i) := by
  apply P.inj
  rw [P.pts_act, P.pts_act, P.pts_act]; rfl

theorem act_one (i : Fin n) : P.act 1 i = i := by
  apply P.inj
  rw [P.pts_act]; rfl

/-- The permutation of the singular points induced by an isometry. -/
@[expose] noncomputable def rhoFun (g : Orth m) : Equiv.Perm (Fin n) where
  toFun := P.act g
  invFun := P.act g⁻¹
  left_inv := fun i => by rw [← P.act_mul, inv_mul_cancel, P.act_one]
  right_inv := fun i => by rw [← P.act_mul, mul_inv_cancel, P.act_one]

/-- The permutation action of the orthogonal group on the singular points. -/
@[expose] noncomputable def rho : Orth m →* Equiv.Perm (Fin n) where
  toFun := P.rhoFun
  map_one' := Equiv.ext fun i => P.act_one i
  map_mul' g h := Equiv.ext fun i => P.act_mul g h i

theorem rho_apply (g : Orth m) (i : Fin n) : P.rho g i = P.act g i := rfl

theorem pts_rho (g : Orth m) (i : Fin n) : P.pts (P.rho g i) = g.1 (P.pts i) :=
  P.pts_act g i

/-- If the singular vectors span `V`, the action is faithful. -/
theorem rho_injective
    (hspan : ∀ j : Idx m, ∃ L : List (Fin n), (L.map P.pts).sum = Pi.single j 1) :
    Function.Injective P.rho := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hfix : ∀ i, g.1 (P.pts i) = P.pts i := by
    intro i
    rw [← P.pts_rho, hg]; rfl
  have hsum : ∀ L : List (Fin n), g.1 (L.map P.pts).sum = (L.map P.pts).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih => simp [map_add, hfix a, ih]
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.pi_ext
  intro j c
  obtain ⟨L, hL⟩ := hspan j
  have h1 : g.1 (Pi.single j 1) = Pi.single j 1 := by rw [← hL]; exact hsum L
  have h2 : (Pi.single j c : V m) = c • Pi.single j 1 := by
    ext x; simp [Pi.single_apply]
  show g.1 (Pi.single j c) = Pi.single j c
  rw [h2, map_smul, h1]

end PtsData

end CFSG.LeanEval.Ore.OmM2
