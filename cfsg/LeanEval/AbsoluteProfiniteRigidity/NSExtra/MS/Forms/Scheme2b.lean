module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Schemes

/-!
# Forms families: the case 2b scheme (field centre `≠ K`)

`BLUEPRINT-MSForms.md` §2.  Case 2b: `V|Ĺ` semisimple and the centre `Z` of the commutant is a field `≠ K`; `Y Ĺ = N(Z)`.  Naturality under semilinear conjugation (`semiConjMat`), and the normaliser lemmas for the scheme.

**References.** Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984); Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, Ch. 4; the scheme count is the Mann–Shalev step of Nikolov–Segal, *On finitely generated profinite groups, I*, Ann. Math. 165 (2007) (arXiv 1102.3037), §§ on the class bound.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-! ### Semilinear conjugation on matrices -/

/-- The semilinear conjugation `X ↦ A · φ(X) · A⁻¹` on matrices. -/
def semiConjMat (A : GL ι K) (φ : K ≃+* K) (X : Matrix ι ι K) : Matrix ι ι K :=
  (A : Matrix ι ι K) * X.map φ.toRingHom * ((A⁻¹ : GL ι K) : Matrix ι ι K)

/-- `A⁻¹ * A = 1` as matrices. -/
lemma inv_mul_val (A : GL ι K) : ((A⁻¹ : GL ι K) : Matrix ι ι K) * (A : Matrix ι ι K) = 1 := by
  rw [← Units.val_mul]; simp

/-- `A * A⁻¹ = 1` as matrices. -/
lemma mul_inv_val (A : GL ι K) : (A : Matrix ι ι K) * ((A⁻¹ : GL ι K) : Matrix ι ι K) = 1 := by
  rw [← Units.val_mul]; simp

/-- `semiConjMat A φ` is multiplicative. -/
lemma semiConjMat_mul (A : GL ι K) (φ : K ≃+* K) (X Y : Matrix ι ι K) :
    semiConjMat A φ (X * Y) = semiConjMat A φ X * semiConjMat A φ Y := by
  have h := inv_mul_val A
  calc semiConjMat A φ (X * Y)
      = (A : Matrix ι ι K) * X.map φ.toRingHom * (((A⁻¹ : GL ι K) : Matrix ι ι K) * A) *
        Y.map φ.toRingHom * ((A⁻¹ : GL ι K) : Matrix ι ι K) := by
        simp [semiConjMat, Matrix.map_mul, mul_assoc]
    _ = _ := by rw [h]; simp [semiConjMat, mul_assoc]

/-- `semiConjMat A φ` is injective. -/
lemma semiConjMat_injective (A : GL ι K) (φ : K ≃+* K) :
    Function.Injective (semiConjMat A φ) := by
  intro X Y h
  have h1 := inv_mul_val A
  have h2 := mul_inv_val A
  have : ((A⁻¹ : GL ι K) : Matrix ι ι K) * semiConjMat A φ X * (A : Matrix ι ι K) =
      ((A⁻¹ : GL ι K) : Matrix ι ι K) * semiConjMat A φ Y * (A : Matrix ι ι K) := by rw [h]
  simp only [semiConjMat] at this
  have e : ∀ Z : Matrix ι ι K, ((A⁻¹ : GL ι K) : Matrix ι ι K) *
      ((A : Matrix ι ι K) * Z.map φ.toRingHom * ((A⁻¹ : GL ι K) : Matrix ι ι K)) * (A : Matrix ι ι K)
      = Z.map φ.toRingHom := by
    intro Z
    calc _ = (((A⁻¹ : GL ι K) : Matrix ι ι K) * A) * Z.map φ.toRingHom *
          (((A⁻¹ : GL ι K) : Matrix ι ι K) * A) := by simp only [mul_assoc]
      _ = _ := by rw [h1]; simp
  rw [e, e] at this
  ext i j
  have := congrFun (congrFun this i) j
  simpa using this

/-- `semiConjMat A φ` is surjective. -/
lemma semiConjMat_surjective (A : GL ι K) (φ : K ≃+* K) :
    Function.Surjective (semiConjMat A φ) := by
  intro Z
  refine ⟨(((A⁻¹ : GL ι K) : Matrix ι ι K) * Z * (A : Matrix ι ι K)).map φ.symm.toRingHom, ?_⟩
  have h1 := inv_mul_val A
  have h2 := mul_inv_val A
  simp only [semiConjMat]
  rw [Matrix.map_map]
  have : φ.toRingHom.comp φ.symm.toRingHom = RingHom.id K := by ext; simp
  have e : (fun x => φ.toRingHom (φ.symm.toRingHom x)) = id := by funext x; simp
  rw [show (φ.toRingHom ∘ φ.symm.toRingHom) = id from e]
  simp only [Matrix.map_id]
  calc _ = ((A : Matrix ι ι K) * (A⁻¹ : GL ι K)) * Z * ((A : Matrix ι ι K) * (A⁻¹ : GL ι K)) := by
        simp only [mul_assoc]
    _ = Z := by rw [h2]; simp

/-- The matrix of `semiConj A φ g` is `semiConjMat A φ g`. -/
lemma semiConjMat_val (A : GL ι K) (φ : K ≃+* K) (g : GL ι K) :
    semiConjMat A φ (g : Matrix ι ι K) = ((semiConj A φ g : GL ι K) : Matrix ι ι K) := by
  simp [semiConjMat, semiConj, fieldAutGL, MulAut.conj_apply, Matrix.GeneralLinearGroup.map]

/-- Key transport lemma: the image of a normaliser under a semilinear conjugation. -/
lemma map_normSet_semiConj (A : GL ι K) (φ : K ≃+* K) (R : Set (Matrix ι ι K)) :
    (normSet R).map (semiConj A φ).toMonoidHom = normSet (semiConjMat A φ '' R) := by
  have hinj := semiConjMat_injective A φ
  have key : ∀ x : GL ι K, x ∈ normSet R ↔ semiConj A φ x ∈ normSet (semiConjMat A φ '' R) := by
    intro x
    have hx : ∀ X : Matrix ι ι K, (semiConj A φ x : Matrix ι ι K) * semiConjMat A φ X *
        ((semiConj A φ x)⁻¹ : GL ι K) = semiConjMat A φ ((x : Matrix ι ι K) * X * (x⁻¹ : GL ι K)) := by
      intro X
      rw [semiConjMat_mul, semiConjMat_mul, ← semiConjMat_val, ← map_inv, ← semiConjMat_val]
    show (∀ X, X ∈ R ↔ (x : Matrix ι ι K) * X * (x⁻¹ : GL ι K) ∈ R) ↔
      ∀ Z, Z ∈ semiConjMat A φ '' R ↔
        (semiConj A φ x : Matrix ι ι K) * Z * ((semiConj A φ x)⁻¹ : GL ι K) ∈ semiConjMat A φ '' R
    constructor
    · intro h Z
      obtain ⟨X, rfl⟩ := semiConjMat_surjective A φ Z
      rw [hx, hinj.mem_set_image, hinj.mem_set_image]; exact h X
    · intro h X
      have := h (semiConjMat A φ X)
      rwa [hx, hinj.mem_set_image, hinj.mem_set_image] at this
  ext y
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (key x).1 hx
  · intro hy
    exact ⟨(semiConj A φ).symm y, (key _).2 (by simpa using hy), by simp⟩

/-- Unfolding membership in the commutant: `X` commutes with every `h ∈ H`. -/
lemma mem_commutant_iff (H : Subgroup (GL ι K)) (X : Matrix ι ι K) :
    X ∈ commutant H ↔ ∀ h ∈ H, X * (h : Matrix ι ι K) = (h : Matrix ι ι K) * X := Iff.rfl

/-- Unfolding membership in the centre of the commutant. -/
lemma mem_commCenter_iff (H : Subgroup (GL ι K)) (X : Matrix ι ι K) :
    X ∈ commCenter H ↔ X ∈ commutant H ∧ ∀ Y ∈ commutant H, X * Y = Y * X := Iff.rfl

/-- If `H` is stable under `semiConj A φ`, `semiConjMat A φ` preserves membership in the commutant of `H`. -/
lemma semiConjMat_mem_commutant {H : Subgroup (GL ι K)} {A : GL ι K} {φ : K ≃+* K}
    (hH : H.map (semiConj A φ).toMonoidHom = H) (X : Matrix ι ι K) :
    semiConjMat A φ X ∈ commutant H ↔ X ∈ commutant H := by
  have hinj := semiConjMat_injective A φ
  have h1 : ∀ h ∈ H, semiConj A φ h ∈ H := fun h hh => by
    rw [← hH]; exact Subgroup.mem_map_of_mem _ hh
  have h2 : ∀ h' ∈ H, ∃ h ∈ H, semiConj A φ h = h' := fun h' hh' => by
    have : h' ∈ H.map (semiConj A φ).toMonoidHom := by rw [hH]; exact hh'
    obtain ⟨h, hh, e⟩ := Subgroup.mem_map.1 this
    exact ⟨h, hh, e⟩
  rw [mem_commutant_iff, mem_commutant_iff]
  constructor
  · intro hX h hh
    have := hX _ (h1 h hh)
    rw [← semiConjMat_val, ← semiConjMat_mul, ← semiConjMat_mul] at this
    exact hinj this
  · intro hX h' hh'
    obtain ⟨h, hh, rfl⟩ := h2 h' hh'
    rw [← semiConjMat_val, ← semiConjMat_mul, ← semiConjMat_mul, hX h hh]

/-- If `H` is stable under `semiConj A φ`, `semiConjMat A φ` preserves membership in the centre of the commutant of `H`. -/
lemma semiConjMat_mem_commCenter {H : Subgroup (GL ι K)} {A : GL ι K} {φ : K ≃+* K}
    (hH : H.map (semiConj A φ).toMonoidHom = H) (X : Matrix ι ι K) :
    semiConjMat A φ X ∈ commCenter H ↔ X ∈ commCenter H := by
  have hinj := semiConjMat_injective A φ
  have hc := semiConjMat_mem_commutant hH
  rw [mem_commCenter_iff, mem_commCenter_iff, hc]
  refine and_congr_right fun _ => ⟨fun hX Y hY => ?_, fun hX Y hY => ?_⟩
  · have := hX _ ((hc Y).2 hY)
    rw [← semiConjMat_mul, ← semiConjMat_mul] at this
    exact hinj this
  · obtain ⟨Y0, rfl⟩ := semiConjMat_surjective A φ Y
    rw [← semiConjMat_mul, ← semiConjMat_mul, hX Y0 ((hc Y0).1 hY)]

/-- If `H` is stable under `semiConj A φ`, `semiConjMat A φ` maps the centre of the commutant of `H` onto itself. -/
lemma image_semiConjMat_commCenter {H : Subgroup (GL ι K)} {A : GL ι K} {φ : K ≃+* K}
    (hH : H.map (semiConj A φ).toMonoidHom = H) :
    semiConjMat A φ '' (commCenter H : Set (Matrix ι ι K)) = commCenter H := by
  ext Z
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (semiConjMat_mem_commCenter hH X).2 hX
  · intro hZ
    obtain ⟨X, rfl⟩ := semiConjMat_surjective A φ Z
    exact ⟨X, (semiConjMat_mem_commCenter hH X).1 hZ, rfl⟩

/-- `H` normalises the centre of its own commutant (case 2b). -/
lemma le_normSet_commCenter_2b (H : Subgroup (GL ι K)) :
    H ≤ normSet (commCenter H : Set (Matrix ι ι K)) := by
  intro g hg X
  have hinv := inv_mul_val g
  have hinv' := mul_inv_val g
  have hX : ∀ k ∈ H, ∀ Y ∈ commCenter H,
      (k : Matrix ι ι K) * Y * (k⁻¹ : GL ι K) = Y := fun k hk Y hY => by
    rw [← (mem_commutant_iff H Y).1 hY.1 k hk, mul_assoc, mul_inv_val, mul_one]
  have e : ∀ Y : Matrix ι ι K, ((g⁻¹ : GL ι K) : Matrix ι ι K) *
      ((g : Matrix ι ι K) * Y * (g⁻¹ : GL ι K)) * (g : Matrix ι ι K) = Y := fun Y => by
    calc _ = (((g⁻¹ : GL ι K) : Matrix ι ι K) * g) * Y * (((g⁻¹ : GL ι K) : Matrix ι ι K) * g) := by
          simp only [mul_assoc]
      _ = Y := by rw [hinv]; simp
  constructor
  · intro h; show _ ∈ commCenter H; rw [hX g hg X h]; exact h
  · intro h
    have := hX g⁻¹ (H.inv_mem hg) _ h
    rw [inv_inv, e] at this
    show X ∈ commCenter H
    rw [this]; exact h

/-- Scalar matrices normalise every set of matrices (case 2b). -/
lemma scalars_le_normSet_2b {C : Set (Matrix ι ι K)} : StatedScalars ι K ≤ normSet C := by
  intro g hg X
  obtain ⟨c, rfl⟩ := hg
  have : ((Matrix.GeneralLinearGroup.scalar ι c : GL ι K) : Matrix ι ι K) * X *
      (((Matrix.GeneralLinearGroup.scalar ι c)⁻¹ : GL ι K) : Matrix ι ι K) = X := by
    have hc : Matrix.scalar ι c.1 * X = X * Matrix.scalar ι c.1 :=
      (Matrix.scalar_commute c.1 (fun r' => Commute.all _ _) X).eq
    rw [Matrix.GeneralLinearGroup.coe_scalar, hc, mul_assoc, ← Matrix.GeneralLinearGroup.coe_scalar,
      mul_inv_val, mul_one]
  rw [this]

variable [Fintype K]

/-- A matrix algebra over a finite field has only finitely many subalgebras. -/
instance : Finite (Subalgebra K (Matrix ι ι K)) :=
  Finite.of_injective (fun C : Subalgebra K (Matrix ι ι K) => (C : Set (Matrix ι ι K)))
    SetLike.coe_injective

variable {Ŝ G : Subgroup (GL ι K)} {σ : K →+* K} {ε : K}
  {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}

/-! ### Properness: reducedness of the centre of the commutant -/

/-- A matrix acting as zero on all vectors is zero. -/
lemma eq_zero_of_mulVec_eq_zero {x : Matrix ι ι K} (h : ∀ v, x *ᵥ v = 0) : x = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- Matrices acting identically on all vectors are equal. -/
lemma eq_of_mulVec_eq {M N : Matrix ι ι K} (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  have : M - N = 0 := eq_zero_of_mulVec_eq_zero fun v => by
    rw [Matrix.sub_mulVec, h v, sub_self]
  exact sub_eq_zero.1 this

/-- In a semisimple representation, every invariant subspace is the image of a projection in the
commutant. -/
lemma exists_proj_commutant {H : Subgroup (GL ι K)} (hH : IsSemisimpleRep H)
    (W : Submodule K (ι → K)) (hW : IsInvSub H W) :
    ∃ P : Matrix ι ι K, P ∈ commutant H ∧ (∀ v, P *ᵥ v ∈ W) ∧ ∀ v ∈ W, P *ᵥ v = v := by
  obtain ⟨W', hW', hc⟩ := hH W hW
  let P : (ι → K) →ₗ[K] (ι → K) := W.subtype ∘ₗ Submodule.linearProjOfIsCompl W W' hc
  have hPW : ∀ v, P v ∈ W := fun v => (Submodule.linearProjOfIsCompl W W' hc v).2
  have hPid : ∀ v ∈ W, P v = v := fun v hv => by
    exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hc ⟨v, hv⟩)
  have hP0 : ∀ v ∈ W', P v = 0 := fun v hv => by
    have : Submodule.linearProjOfIsCompl W W' hc v = 0 :=
      Submodule.linearProjOfIsCompl_apply_right hc ⟨v, hv⟩
    show ((Submodule.linearProjOfIsCompl W W' hc v : W) : ι → K) = 0
    rw [this]; rfl
  have hPm : ∀ v, LinearMap.toMatrix' P *ᵥ v = P v := fun v => by
    have := congrArg (fun f => f v) (Matrix.toLin'_toMatrix' P)
    simpa [Matrix.toLin'_apply] using this
  refine ⟨LinearMap.toMatrix' P, ?_, fun v => by rw [hPm]; exact hPW v,
    fun v hv => by rw [hPm]; exact hPid v hv⟩
  rw [mem_commutant_iff]
  intro h hh
  apply eq_of_mulVec_eq
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPm, hPm]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ W')
  have h1 : (h : Matrix ι ι K) *ᵥ a ∈ W := hW h hh a ha
  have h2 : (h : Matrix ι ι K) *ᵥ b ∈ W' := hW' h hh b hb
  rw [Matrix.mulVec_add, map_add, map_add, hPid _ h1, hP0 _ h2, hPid _ ha, hP0 _ hb]
  simp

/-- The kernel of an element of the commutant of `H` is an `H`-invariant subspace. -/
lemma IsInvSub_ker {H : Subgroup (GL ι K)} {x : Matrix ι ι K} (hx : x ∈ commutant H) :
    IsInvSub H (LinearMap.ker (Matrix.toLin' x)) := by
  intro h hh v hv
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
  rw [Matrix.mulVec_mulVec, (mem_commutant_iff H x).1 hx h hh, ← Matrix.mulVec_mulVec, hv,
    Matrix.mulVec_zero]

/-- The centre of the commutant of a semisimple representation is reduced (square-zero part). -/
lemma commCenter_sq_zero_2b {H : Subgroup (GL ι K)} (hH : IsSemisimpleRep H) {x : Matrix ι ι K}
    (hx : x ∈ commCenter H) (h2 : x * x = 0) : x = 0 := by
  obtain ⟨P, hP, hPW, hPid⟩ := exists_proj_commutant hH _ (IsInvSub_ker hx.1)
  have hc : x * P = P * x := hx.2 P hP
  apply eq_zero_of_mulVec_eq_zero
  intro v
  have h1 : x *ᵥ (x *ᵥ v) = 0 := by rw [Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]
  have h3 : x *ᵥ (P *ᵥ v) = 0 := by
    simpa [Matrix.toLin'_apply] using hPW v
  have := hPid (x *ᵥ v) (by simpa [Matrix.toLin'_apply] using h1)
  rw [← this, Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, h3]

/-- The centre of the commutant as a commutative ring. -/
abbrev commCenterCommRing (H : Subgroup (GL ι K)) : CommRing (commCenter H) :=
  { (inferInstance : Ring (commCenter H)) with
    mul_comm := fun a b => Subtype.ext (((mem_commCenter_iff H _).1 a.2).2 b ((mem_commCenter_iff H _).1 b.2).1) }

/-- If the centre of the commutant has no nontrivial idempotent, each of its idempotents is `0` or `1`. -/
lemma commCenter_idem {H : Subgroup (GL ι K)} (hid : ¬ HasNontrivIdem (commCenter H))
    {e : Matrix ι ι K} (he : e ∈ commCenter H) (h : e * e = e) : e = 0 ∨ e = 1 := by
  by_contra hcon
  push Not at hcon
  exact hid ⟨e, he, h, hcon.1, hcon.2⟩

/-- The centre of the commutant is a field, when `V` is semisimple, `Z` has no nontrivial
idempotents, and `Z` is not scalar. -/
lemma commCenter_isField {H : Subgroup (GL ι K)} (hH : IsSemisimpleRep H)
    (hid : ¬ HasNontrivIdem (commCenter H)) (hns : ¬ IsScalarAlg (commCenter H)) :
    @IsField (commCenter H) (commCenterCommRing H).toSemiring := by
  letI := commCenterCommRing H
  haveI : Finite (commCenter H) := inferInstance
  haveI : IsReduced (commCenter H) := by
    refine (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun x hx => ?_
    refine Subtype.ext (commCenter_sq_zero_2b hH x.2 ?_)
    simpa [sq] using congrArg Subtype.val hx
  haveI : Nontrivial (commCenter H) := by
    have : ∃ X ∈ commCenter H, ∀ c : K, X ≠ c • 1 := by
      simpa [IsScalarAlg] using hns
    obtain ⟨X, hX, hXc⟩ := this
    refine ⟨⟨⟨X, hX⟩, 0, fun h => hXc 0 ?_⟩⟩
    simpa using congrArg Subtype.val h
  refine ⟨exists_pair_ne _, mul_comm, fun {x} hx => ?_⟩
  obtain ⟨a, k, hak⟩ : ∃ a k : ℕ, x ^ a = x ^ (a + k + 1) := by
    obtain ⟨a, b, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x ^ n)
    rcases lt_or_gt_of_ne hne with h' | h'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h'
      exact ⟨a, k, h⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h'
      exact ⟨b, k, h.symm⟩
  set y : commCenter H := x ^ k with hy
  have h0 : x ^ a = x ^ (a + 1) * y := by rw [hak, hy]; ring
  have h1 : x ^ (a + 1) = x ^ (a + 1 + 1) * y := by
    calc x ^ (a + 1) = x * x ^ a := by ring
      _ = x * (x ^ (a + 1) * y) := by rw [← h0]
      _ = _ := by ring
  have hj : ∀ j : ℕ, x ^ (a + 1) = x ^ (a + 1 + j) * y ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc x ^ (a + 1) = x ^ (a + 1 + j) * y ^ j := ih
        _ = x ^ j * x ^ (a + 1) * y ^ j := by ring
        _ = x ^ j * (x ^ (a + 1 + 1) * y) * y ^ j := by rw [← h1]
        _ = x ^ (a + 1 + (j + 1)) * y ^ (j + 1) := by ring
  set e : commCenter H := x ^ (a + 1) * y ^ (a + 1) with he
  have hee : e * e = e := by
    calc e * e = (x ^ (a + 1 + (a + 1)) * y ^ (a + 1)) * y ^ (a + 1) := by rw [he]; ring
      _ = e := by rw [← hj (a + 1)]
  have hee' : (e : Matrix ι ι K) * e = e := congrArg Subtype.val hee
  rcases commCenter_idem hid e.2 hee' with h | h
  · exfalso
    have he0 : e = 0 := Subtype.ext h
    apply hx
    have : x ^ (a + 1) = 0 := by
      rw [hj (a + 1)]
      calc x ^ (a + 1 + (a + 1)) * y ^ (a + 1) = x ^ (a + 1) * e := by rw [he]; ring
        _ = 0 := by rw [he0, mul_zero]
    exact IsReduced.eq_zero x ⟨a + 1, this⟩
  · have he1 : e = 1 := Subtype.ext h
    refine ⟨x ^ a * y ^ (a + 1), ?_⟩
    rw [← he1, he]; ring

/-- Unfolding membership in `normSet R` (case 2b). -/
lemma mem_normSet_iff_2b (R : Set (Matrix ι ι K)) (g : GL ι K) :
    g ∈ normSet R ↔ ∀ X, X ∈ R ↔ (g : Matrix ι ι K) * X * (g⁻¹ : GL ι K) ∈ R := Iff.rfl

/-- `g (g⁻¹ Y g) g⁻¹ = Y`. -/
lemma conj_cancel1 (g : GL ι K) (Y : Matrix ι ι K) :
    (g : Matrix ι ι K) * (((g⁻¹ : GL ι K) : Matrix ι ι K) * Y * g) * ((g⁻¹ : GL ι K) : Matrix ι ι K)
      = Y := by
  calc _ = ((g : Matrix ι ι K) * ((g⁻¹ : GL ι K) : Matrix ι ι K)) * Y *
        ((g : Matrix ι ι K) * ((g⁻¹ : GL ι K) : Matrix ι ι K)) := by simp only [mul_assoc]
    _ = Y := by rw [mul_inv_val]; simp

/-- `g⁻¹ (g Y g⁻¹) g = Y`. -/
lemma conj_cancel2 (g : GL ι K) (Y : Matrix ι ι K) :
    ((g⁻¹ : GL ι K) : Matrix ι ι K) * ((g : Matrix ι ι K) * Y * ((g⁻¹ : GL ι K) : Matrix ι ι K)) * g
      = Y := by
  calc _ = (((g⁻¹ : GL ι K) : Matrix ι ι K) * g) * Y * (((g⁻¹ : GL ι K) : Matrix ι ι K) * g) := by
        simp only [mul_assoc]
    _ = Y := by rw [inv_mul_val]; simp

/-- Conjugation by an element of `normSet C` as a `K`-algebra automorphism of `C`. -/
noncomputable def conjAlg (C : Subalgebra K (Matrix ι ι K))
    (g : normSet (C : Set (Matrix ι ι K))) : C ≃ₐ[K] C where
  toFun x := ⟨(g : GL ι K) * (x : Matrix ι ι K) * ((g : GL ι K)⁻¹ : GL ι K),
    (mem_normSet_iff_2b _ _).1 g.2 x |>.1 x.2⟩
  invFun x := ⟨(((g : GL ι K)⁻¹ : GL ι K) : Matrix ι ι K) * (x : Matrix ι ι K) * (g : GL ι K), by
    refine ((mem_normSet_iff_2b _ _).1 g.2 _).2 ?_
    rw [conj_cancel1]; exact x.2⟩
  left_inv x := Subtype.ext (conj_cancel2 _ _)
  right_inv x := Subtype.ext (conj_cancel1 _ _)
  map_mul' x y := Subtype.ext (by
    have := inv_mul_val (g : GL ι K)
    set A : Matrix ι ι K := ((g : GL ι K) : Matrix ι ι K) with hA
    set Gi : Matrix ι ι K := (((g : GL ι K)⁻¹ : GL ι K) : Matrix ι ι K) with hGi
    calc _ = A * (x : Matrix ι ι K) * 1 * (y : Matrix ι ι K) * Gi := by
          simp only [Subalgebra.coe_mul, mul_one, mul_assoc]; rfl
      _ = A * (x : Matrix ι ι K) * (Gi * A) * (y : Matrix ι ι K) * Gi := by rw [this]
      _ = _ := by simp only [Subalgebra.coe_mul, mul_assoc]; rfl)
  map_add' x y := Subtype.ext (by simp [mul_add, add_mul])
  commutes' c := Subtype.ext (by
    simp only [Algebra.algebraMap_eq_smul_one]
    simp [mul_smul_comm, smul_mul_assoc, mul_inv_val])

/-- The conjugation action of `normSet C` on `C`. -/
noncomputable def conjHom (C : Subalgebra K (Matrix ι ι K)) :
    normSet (C : Set (Matrix ι ι K)) →* (C ≃ₐ[K] C) where
  toFun := conjAlg C
  map_one' := AlgEquiv.ext fun x => Subtype.ext (by simp [conjAlg])
  map_mul' g h := AlgEquiv.ext fun x => Subtype.ext (by
    simp [conjAlg, mul_assoc])

/-- Scalar matrices commute with everything, so conjugation by a scalar is trivial. -/
lemma conj_scalar {g : GL ι K} (hg : g ∈ StatedScalars ι K) (X : Matrix ι ι K) :
    (g : Matrix ι ι K) * X * (g⁻¹ : GL ι K) = X := by
  obtain ⟨c, rfl⟩ := hg
  have hc : Matrix.scalar ι c.1 * X = X * Matrix.scalar ι c.1 :=
    (Matrix.scalar_commute c.1 (fun r' => Commute.all _ _) X).eq
  rw [Matrix.GeneralLinearGroup.coe_scalar, hc, mul_assoc, ← Matrix.GeneralLinearGroup.coe_scalar,
    mul_inv_val, mul_one]

/-- Properness: a subgroup of the normaliser of a non-scalar field centre cannot contain `Ŝ`. -/
theorem not_le_normSet_commCenter_2b (hF : FormFamilyData Ŝ G σ ε B) (hS : LargeSimple Ŝ)
    {H : Subgroup (GL ι K)} (hH : IsSemisimpleRep H) (hid : ¬ HasNontrivIdem (commCenter H))
    (hns : ¬ IsScalarAlg (commCenter H)) :
    ¬ Ŝ ≤ normSet (commCenter H : Set (Matrix ι ι K)) := by
  intro hle
  letI : Field (commCenter H) := (commCenter_isField hH hid hns).toField
  have hcommA : ∀ a b : commCenter H ≃ₐ[K] commCenter H, a * b = b * a := fun a b => by
    letI : CommGroup (commCenter H ≃ₐ[K] commCenter H) := IsCyclic.commGroup
    exact mul_comm a b
  let ρ : Ŝ →* (commCenter H ≃ₐ[K] commCenter H) :=
    (conjHom (commCenter H)).comp (Subgroup.inclusion hle)
  have hker : (StatedScalars ι K).subgroupOf Ŝ ≤ ρ.ker := by
    intro s hs
    rw [MonoidHom.mem_ker]
    exact AlgEquiv.ext fun x => Subtype.ext (by
      simpa [ρ, conjHom, conjAlg] using conj_scalar hs x.1)
  let ρ' : StatedProj Ŝ →* (commCenter H ≃ₐ[K] commCenter H) :=
    QuotientGroup.lift _ ρ hker
  have hρ' : ∀ g : Ŝ, ρ' (projS Ŝ g) = ρ g := fun g => QuotientGroup.lift_mk' _ _ g
  obtain ⟨X, hX, hXc⟩ : ∃ X ∈ commCenter H, ∀ c : K, X ≠ c • 1 := by
    simpa [IsScalarAlg] using hns
  rcases hS.simple.eq_bot_or_eq_top_of_normal ρ'.ker with hk | hk
  · have hinj : Function.Injective ρ' := (MonoidHom.ker_eq_bot_iff ρ').1 hk
    refine hS.nonabelian (isMulCommutative_iff.2 fun a b => hinj ?_)
    rw [map_mul, map_mul]; exact hcommA _ _
  · have h1 : ∀ g : Ŝ, ρ g = 1 := fun g => by
      rw [← hρ']
      have : projS Ŝ g ∈ ρ'.ker := by rw [hk]; trivial
      exact (MonoidHom.mem_ker).1 this
    have hcomm : X ∈ commutant Ŝ := by
      rw [mem_commutant_iff]
      intro g hg
      have key0 := DFunLike.congr_fun (h1 ⟨g, hg⟩) ⟨X, hX⟩
      have key : (g : Matrix ι ι K) * X * ((g⁻¹ : GL ι K) : Matrix ι ι K) = X :=
        congrArg Subtype.val key0
      calc X * g = ((g : Matrix ι ι K) * X * ((g⁻¹ : GL ι K) : Matrix ι ι K)) * g := by rw [key]
        _ = g * X := by rw [mul_assoc, mul_assoc, inv_mul_val, mul_one]
    obtain ⟨c, hc⟩ := hF.scalarComm X hcomm
    exact hXc c hc

/-- **Scheme 2b** (extension field; `Y = N(Z)`). -/
theorem hasScheme_D2b (hF : FormFamilyData Ŝ G σ ε B) (hS : LargeSimple Ŝ) {b : ℕ}
    (hO : AlgOrbitBound G (ctr2b Ŝ) b) : HasScheme (D2b Ŝ) b := by
  obtain ⟨R, hRcard, hR⟩ := hO
  refine hasScheme_of_linear hF.autSemilinear
    (fun H => normSet (commCenter H : Set (Matrix ι ι K))) ?_ ?_ ?_ ?_ ?_
  · intro L _; exact le_normSet_commCenter_2b _
  · intro L _; exact scalars_le_normSet_2b
  · rintro L ⟨hs, hid, hns⟩; exact not_le_normSet_commCenter_2b hF hS hs hid hns
  · intro A φ _ L _ hL
    show (normSet _).map _ = normSet _
    rw [map_normSet_semiConj, image_semiConjMat_commCenter hL]
  · refine ⟨(fun r : Subalgebra K (Matrix ι ι K) => normSet (r : Set (Matrix ι ι K))) '' R, ?_, ?_⟩
    · rw [Nat.card_coe_set_eq]
      refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
      rw [← Nat.card_coe_set_eq]; exact hRcard
    · rintro L ⟨hs, hid, hns⟩
      obtain ⟨r, hr, g, hg, hset⟩ := hR (commCenter (liftS Ŝ L))
        ⟨liftS Ŝ L, Subgroup.map_subtype_le _, hs, hid, hns, rfl⟩
      refine ⟨_, ⟨r, hr, rfl⟩, g, RingEquiv.refl K, hF.normalizes g hg, ?_⟩
      show (normSet _).map _ = normSet _
      rw [map_normSet_semiConj, hset]
      congr 2

end NikolovSegal.MS.Forms
