module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Schemes

/-!
# Forms families: conjugation machinery for the commutant schemes (`Scheme2c`)

`BLUEPRINT-MSForms.md` §2, case 2c.  Auxiliary definitions and lemmas for `Scheme2c.lean`:
conjugation `X ↦ A X A⁻¹` and semilinear conjugation `X ↦ A φ(X) A⁻¹` as ring automorphisms of
`M_ι(K)`, transport of normaliser membership along them, scalars as the centre of `GL ι K`, and
the conjugation action of a normaliser on a subalgebra.

**References.** Aschbacher (1984), class C4; Kleidman–Liebeck §4.4.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- Conjugation `X ↦ A X A⁻¹` as a ring automorphism of `M_ι(K)`. -/
noncomputable def conjRE (A : GL ι K) : Matrix ι ι K ≃+* Matrix ι ι K where
  toFun X := (A : Matrix ι ι K) * X * ((A⁻¹ : GL ι K) : Matrix ι ι K)
  invFun Y := ((A⁻¹ : GL ι K) : Matrix ι ι K) * Y * (A : Matrix ι ι K)
  left_inv X := by
    simp only [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul]; simp
  right_inv Y := by
    simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul]; simp
  map_mul' X Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((A⁻¹ : GL ι K) : Matrix ι ι K), ← Units.val_mul]; simp
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]

/-- `conjRE A` sends `X` to `A X A⁻¹`. -/
lemma conjRE_apply (A : GL ι K) (X : Matrix ι ι K) :
    conjRE A X = (A : Matrix ι ι K) * X * ((A⁻¹ : GL ι K) : Matrix ι ι K) := rfl

/-- The semilinear conjugation `X ↦ A φ(X) A⁻¹` as a ring automorphism of `M_ι(K)`. -/
noncomputable def semiRE (A : GL ι K) (φ : K ≃+* K) : Matrix ι ι K ≃+* Matrix ι ι K :=
  (RingEquiv.mapMatrix φ).trans (conjRE A)

/-- The matrix of `semiConj A φ x` is `semiRE A φ` applied to the matrix of `x`. -/
lemma coe_semiConj_2c (A : GL ι K) (φ : K ≃+* K) (x : GL ι K) :
    ((semiConj A φ x : GL ι K) : Matrix ι ι K) = semiRE A φ (x : Matrix ι ι K) := by
  simp [semiConj, semiRE, fieldAutGL, conjRE_apply]

/-- The matrix of `(semiConj A φ x)⁻¹` is `semiRE A φ` applied to the matrix of `x⁻¹`. -/
lemma coe_semiConj_inv (A : GL ι K) (φ : K ≃+* K) (x : GL ι K) :
    (((semiConj A φ x)⁻¹ : GL ι K) : Matrix ι ι K) = semiRE A φ ((x⁻¹ : GL ι K) : Matrix ι ι K) := by
  rw [← map_inv, coe_semiConj_2c]


/-- Transport of normalisers along a compatible ring automorphism / group automorphism pair. -/
lemma mem_normSet_iff_transport (ψ : Matrix ι ι K ≃+* Matrix ι ι K) (f : GL ι K ≃* GL ι K)
    (hf : ∀ x : GL ι K, ((f x : GL ι K) : Matrix ι ι K) = ψ (x : Matrix ι ι K))
    (hfi : ∀ x : GL ι K, (((f x)⁻¹ : GL ι K) : Matrix ι ι K) = ψ ((x⁻¹ : GL ι K) : Matrix ι ι K))
    {C r : Set (Matrix ι ι K)} (h : ∀ X, X ∈ r ↔ ψ X ∈ C) (g : GL ι K) :
    g ∈ normSet r ↔ f g ∈ normSet C := by
  change (∀ X, X ∈ r ↔ (g : Matrix ι ι K) * X * (g⁻¹ : GL ι K) ∈ r) ↔
    (∀ X, X ∈ C ↔ ((f g : GL ι K) : Matrix ι ι K) * X * ((f g)⁻¹ : GL ι K) ∈ C)
  constructor
  · intro hg X
    obtain ⟨Y, rfl⟩ := ψ.surjective X
    rw [← h, hf, hfi, ← map_mul, ← map_mul, ← h]
    exact hg Y
  · intro hg X
    have := hg (ψ X)
    rw [hf, hfi, ← map_mul, ← map_mul, ← h, ← h] at this
    exact this

/-- If `f` carries `P` onto `Q` (`g ∈ P ↔ f g ∈ Q`), then `P.map f = Q`. -/
lemma map_eq_of_iff {P Q : Subgroup (GL ι K)} (f : GL ι K ≃* GL ι K)
    (h : ∀ g, g ∈ P ↔ f g ∈ Q) : P.map f.toMonoidHom = Q := by
  ext y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (h x).1 hx
  · intro hy; exact ⟨f.symm y, (h _).2 (by simpa using hy), by simp⟩

/-- Normaliser membership is transported by the semilinear conjugation `semiConj A φ` when `C` is stable under `semiRE A φ`. -/
lemma semiConj_normSet_iff (A : GL ι K) (φ : K ≃+* K) {C : Set (Matrix ι ι K)}
    (h : ∀ X, X ∈ C ↔ semiRE A φ X ∈ C) (g : GL ι K) :
    g ∈ normSet C ↔ semiConj A φ g ∈ normSet C :=
  mem_normSet_iff_transport (semiRE A φ) (semiConj A φ) (coe_semiConj_2c A φ) (coe_semiConj_inv A φ)
    h g

/-- A semilinear conjugation fixing `H` fixes its commutant (as a set). -/
lemma semiRE_mem_commutant_iff (A : GL ι K) (φ : K ≃+* K) {H : Subgroup (GL ι K)}
    (hH : H.map (semiConj A φ).toMonoidHom = H) (X : Matrix ι ι K) :
    X ∈ commutant H ↔ semiRE A φ X ∈ commutant H := by
  have key : ∀ h : GL ι K, h ∈ H ↔ semiConj A φ h ∈ H := by
    intro h
    constructor
    · intro hh; rw [← hH]; exact ⟨h, hh, rfl⟩
    · intro hh
      rw [← hH] at hh
      obtain ⟨x, hx, hxh⟩ := hh
      have : x = h := (semiConj A φ).injective hxh
      exact this ▸ hx
  show (∀ h ∈ H, X * (h : Matrix ι ι K) = (h : Matrix ι ι K) * X) ↔
    (∀ h ∈ H, semiRE A φ X * (h : Matrix ι ι K) = (h : Matrix ι ι K) * semiRE A φ X)
  constructor
  · intro hX h hh
    obtain ⟨x, rfl⟩ := (semiConj A φ).surjective h
    rw [coe_semiConj_2c, ← map_mul, ← map_mul, hX x ((key x).2 hh)]
  · intro hX h hh
    have := hX (semiConj A φ h) ((key h).1 hh)
    rw [coe_semiConj_2c, ← map_mul, ← map_mul] at this
    exact (semiRE A φ).injective this


/-- With `φ = id`, `semiRE A` is plain conjugation `conjRE A`. -/
lemma semiRE_refl (A : GL ι K) (X : Matrix ι ι K) :
    semiRE A (RingEquiv.refl K) X = conjRE A X := by
  simp [semiRE]

/-- The scalar subgroup of `GL ι K` is its centre. -/
lemma StatedScalars_eq_center : StatedScalars ι K = Subgroup.center (GL ι K) := by
  rw [StatedScalars, Matrix.GeneralLinearGroup.center_eq_range_scalar]

/-- Scalar matrices commute with every matrix. -/
lemma scalar_mul_comm {x : GL ι K} (hx : x ∈ StatedScalars ι K) (X : Matrix ι ι K) :
    (x : Matrix ι ι K) * X = X * (x : Matrix ι ι K) := by
  rw [StatedScalars_eq_center] at hx
  obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hx
  rw [← ha]
  exact Matrix.scalar_comm a (Commute.all a) X

/-- If the commutant of `H` is all matrices, then `H` consists of scalars. -/
lemma mem_scalars_of_commutant_top {H : Subgroup (GL ι K)} (h : commutant H = ⊤) :
    H ≤ StatedScalars ι K := by
  intro x hx
  rw [StatedScalars_eq_center, Subgroup.mem_center_iff]
  intro z
  apply Units.ext
  have : (z : Matrix ι ι K) ∈ commutant H := by rw [h]; trivial
  rw [Units.val_mul, Units.val_mul]
  exact this x hx

/-- The centre of `GL` is preserved by every automorphism. -/
lemma map_scalars_semiConj (A : GL ι K) (φ : K ≃+* K) :
    (StatedScalars ι K).map (semiConj A φ).toMonoidHom = StatedScalars ι K := by
  rw [StatedScalars_eq_center]
  apply map_eq_of_iff
  intro g
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro h z
    obtain ⟨w, rfl⟩ := (semiConj A φ).surjective z
    rw [← map_mul, ← map_mul, h w]
  · intro h z
    apply (semiConj A φ).injective
    rw [map_mul, map_mul, h]

/-- Conjugation by an element of `normSet D` as an algebra automorphism of `D`. -/
noncomputable def conjAut (D : Subalgebra K (Matrix ι ι K)) (g : normSet (D : Set (Matrix ι ι K))) :
    D ≃ₐ[K] D where
  toFun x := ⟨(g : GL ι K) * (x : Matrix ι ι K) * ((g : GL ι K)⁻¹ : GL ι K),
    ((g.2 x).1 x.2 |> fun h => by simpa using h)⟩
  invFun y := ⟨((g : GL ι K)⁻¹ : GL ι K) * (y : Matrix ι ι K) * (g : GL ι K),
    by
      have := (((g⁻¹ : normSet (D : Set (Matrix ι ι K))).2) y).1 y.2
      simpa using this⟩
  left_inv x := by
    apply Subtype.ext
    simp only [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul]; simp
  right_inv y := by
    apply Subtype.ext
    simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul]; simp
  map_mul' x y := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((((g : GL ι K))⁻¹ : GL ι K) : Matrix ι ι K), ← Units.val_mul]; simp
  map_add' x y := by
    apply Subtype.ext
    simp [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    apply Subtype.ext
    simp [Algebra.algebraMap_eq_smul_one]

/-- The conjugation automorphism of `D` induced by `g` acts by `x ↦ g x g⁻¹`. -/
lemma conjAut_coe (D : Subalgebra K (Matrix ι ι K)) (g : normSet (D : Set (Matrix ι ι K)))
    (x : D) : ((conjAut D g x : D) : Matrix ι ι K) =
      (g : GL ι K) * (x : Matrix ι ι K) * (((g : GL ι K)⁻¹ : GL ι K) : Matrix ι ι K) := rfl

/-- The conjugation action `normSet D →* Aut D`. -/
noncomputable def conjAutHom (D : Subalgebra K (Matrix ι ι K)) :
    normSet (D : Set (Matrix ι ι K)) →* (D ≃ₐ[K] D) where
  toFun := conjAut D
  map_one' := by
    ext x; simp [conjAut_coe]
  map_mul' g h := by
    ext x
    simp only [conjAut_coe, AlgEquiv.mul_apply, Subgroup.coe_mul, _root_.mul_inv_rev,
      Units.val_mul, Matrix.mul_assoc]

/-- The automorphism group of a subalgebra of `M_ι(K)` is finite when `K` is finite. -/
instance finite_algAut [Finite K] (D : Subalgebra K (Matrix ι ι K)) : Finite (D ≃ₐ[K] D) :=
  Finite.of_injective (fun f : D ≃ₐ[K] D => (f : D → D)) AlgEquiv.coe_fun_injective


/-- If `x` conjugates `y` to itself, then `x` and `y` commute. -/
lemma comm_of_conj_eq {x : GL ι K} {y : Matrix ι ι K}
    (e : (x : Matrix ι ι K) * y * ((x⁻¹ : GL ι K) : Matrix ι ι K) = y) :
    y * (x : Matrix ι ι K) = (x : Matrix ι ι K) * y := by
  calc y * (x : Matrix ι ι K) = ((x : Matrix ι ι K) * y * ((x⁻¹ : GL ι K) : Matrix ι ι K)) *
        (x : Matrix ι ι K) := by rw [e]
    _ = (x : Matrix ι ι K) * y := by
      rw [Matrix.mul_assoc, ← Units.val_mul]; simp

/-- If a simple quotient `S` of `Ŝ` (by the scalars) normalises a non-scalar subalgebra `D`, and
`Ŝ` has scalar commutant, then `S` embeds into `Aut D`. -/
lemma card_le_aut [Finite K] {Ŝ : Subgroup (GL ι K)} (hS : IsSimpleGroup (StatedProj Ŝ))
    (hsc : IsScalarCommutant Ŝ) {D : Subalgebra K (Matrix ι ι K)}
    (hnorm : Ŝ ≤ normSet (D : Set (Matrix ι ι K))) (hnon : ¬ IsScalarAlg D) :
    Nat.card (StatedProj Ŝ) ≤ Nat.card (D ≃ₐ[K] D) := by
  let ρ : Ŝ →* (D ≃ₐ[K] D) := (conjAutHom D).comp (Subgroup.inclusion hnorm)
  have hρ : ∀ (x : Ŝ) (y : D), ((ρ x y : D) : Matrix ι ι K) =
      (x : GL ι K) * (y : Matrix ι ι K) * (((x : GL ι K)⁻¹ : GL ι K) : Matrix ι ι K) :=
    fun x y => rfl
  have hker : (StatedScalars ι K).subgroupOf Ŝ ≤ ρ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    apply AlgEquiv.ext
    intro y
    apply Subtype.ext
    rw [hρ]
    have hx' : (x : GL ι K) ∈ StatedScalars ι K := Subgroup.mem_subgroupOf.1 hx
    rw [scalar_mul_comm hx' (y : Matrix ι ι K), Matrix.mul_assoc, ← Units.val_mul]
    simp
  let ρb : StatedProj Ŝ →* (D ≃ₐ[K] D) := QuotientGroup.lift _ ρ hker
  have hρb : ∀ x : Ŝ, ρb (projS Ŝ x) = ρ x := fun x => rfl
  have hn : ρb.ker.Normal := MonoidHom.normal_ker ρb
  rcases hS.eq_bot_or_eq_top_of_normal ρb.ker with h | h
  · exact Nat.card_le_card_of_injective _ ((MonoidHom.ker_eq_bot_iff ρb).1 h)
  · exfalso
    apply hnon
    intro y hy
    apply hsc
    intro x hx
    have h1 : ρb (projS Ŝ ⟨x, hx⟩) = 1 := by
      have : projS Ŝ ⟨x, hx⟩ ∈ ρb.ker := by rw [h]; trivial
      exact this
    rw [hρb] at h1
    have h2 := congrArg (fun f : D ≃ₐ[K] D => ((f ⟨y, hy⟩ : D) : Matrix ι ι K)) h1
    exact comm_of_conj_eq h2

/-- Conjugation by `g` preserves the centraliser of a set preserved by it. -/
lemma mem_centralizer_iff_transport (ψ : Matrix ι ι K ≃+* Matrix ι ι K) {C : Set (Matrix ι ι K)}
    (h : ∀ X, X ∈ C ↔ ψ X ∈ C) (X : Matrix ι ι K) :
    X ∈ Set.centralizer C ↔ ψ X ∈ Set.centralizer C := by
  simp only [Set.mem_centralizer_iff]
  constructor
  · intro hX m hm
    obtain ⟨Y, rfl⟩ := ψ.surjective m
    rw [← map_mul, ← map_mul, hX Y ((h Y).2 hm)]
  · intro hX m hm
    apply ψ.injective
    rw [map_mul, map_mul]
    exact hX _ ((h m).1 hm)

end NikolovSegal.MS.Forms
