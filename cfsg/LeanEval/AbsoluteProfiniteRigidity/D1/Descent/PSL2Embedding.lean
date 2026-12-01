module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs

/-!
# D1 node FNL, helper: descending a conjugation statement to `PSL2`

If `S ≤ SL(2, A)` is conjugated by `g ∈ GL(2, F)` into `SL(2, R)` (with `R → A → F` injective
ring homomorphisms), then `proj S ≤ PSL(2, A)` embeds in `PSL(2, R)`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Matrix

namespace Descent

variable {R A F : Type} [CommRing R] [CommRing A] [CommRing F]

/-- `m ∈ SL(2, R)` is the `g`-conjugate of `M ∈ SL(2, A)`. -/
def Conj (a : A →+* F) (σ : R →+* A) (g : GL (Fin 2) F) (M : SL2 A) (m : SL2 R) : Prop :=
  (g : Matrix (Fin 2) (Fin 2) F) * (M : Matrix (Fin 2) (Fin 2) A).map a =
    (m : Matrix (Fin 2) (Fin 2) R).map (a.comp σ) * (g : Matrix (Fin 2) (Fin 2) F)

variable {a : A →+* F} {σ : R →+* A} {g : GL (Fin 2) F}

/-- The matrix `m` over `R` conjugate to `M` by `g` is unique. -/
theorem conj_unique (ha : Function.Injective a) (hσ : Function.Injective σ) {M : SL2 A}
    {m m' : SL2 R} (h : Conj a σ g M m) (h' : Conj a σ g M m') : m = m' := by
  unfold Conj at h h'
  have h2 : (m : Matrix (Fin 2) (Fin 2) R).map (a.comp σ) * (g : Matrix (Fin 2) (Fin 2) F)
      = (m' : Matrix (Fin 2) (Fin 2) R).map (a.comp σ) * (g : Matrix (Fin 2) (Fin 2) F) := by
    rw [← h, ← h']
  have h3 : (m : Matrix (Fin 2) (Fin 2) R).map (a.comp σ)
      = (m' : Matrix (Fin 2) (Fin 2) R).map (a.comp σ) := by
    have := congrArg (fun X => X * ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) h2
    simpa [Matrix.mul_assoc] using this
  exact Subtype.ext (Matrix.map_injective (ha.comp hσ) h3)

/-- `1` is conjugate to `1`. -/
theorem conj_one : Conj a σ g 1 1 := by
  simp [Conj]

/-- Conjugacy by `g` is multiplicative. -/
theorem conj_mul {M N : SL2 A} {m n : SL2 R} (h : Conj a σ g M m) (h' : Conj a σ g N n) :
    Conj a σ g (M * N) (m * n) := by
  unfold Conj at *
  simp only [SpecialLinearGroup.coe_mul, Matrix.map_mul]
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, h', Matrix.mul_assoc]

/-- Mapping a scalar matrix by a ring hom gives the scalar matrix of the image. -/
theorem map_scalar_eq {R' F' : Type} [CommRing R'] [CommRing F'] (f : R' →+* F') (r : R') :
    (scalar (Fin 2) r).map f = scalar (Fin 2) (f r) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply, Matrix.diagonal_apply, h]

/-- If `B.map f` is scalar and `f` is injective, then `B` is scalar with the corresponding scalar. -/
theorem scalar_of_map {R' F' : Type} [CommRing R'] [CommRing F'] (f : R' →+* F')
    (hf : Function.Injective f) (B : Matrix (Fin 2) (Fin 2) R') (s : F')
    (h : B.map f = scalar (Fin 2) s) : ∃ x, f x = s ∧ B = scalar (Fin 2) x := by
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.scalar_apply] at h00
  refine ⟨B 0 0, h00, Matrix.map_injective hf ?_⟩
  simp only [map_scalar_eq, h00, h]

/-- `g` commutes with every scalar matrix over `F`. -/
theorem g_comm_scalar (s : F) :
    (g : Matrix (Fin 2) (Fin 2) F) * scalar (Fin 2) s = scalar (Fin 2) s * (g : Matrix (Fin 2) (Fin 2) F) := by
  simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ext i j
  simp [mul_comm]

/-- Under conjugacy by `g`, `M` is central in `SL2 A` iff `m` is central in `SL2 R`. -/
theorem conj_center_iff (ha : Function.Injective a) (hσ : Function.Injective σ) {M : SL2 A}
    {m : SL2 R} (h : Conj a σ g M m) :
    M ∈ Subgroup.center (SL2 A) ↔ m ∈ Subgroup.center (SL2 R) := by
  unfold Conj at h
  have hl : ∀ X Y : Matrix (Fin 2) (Fin 2) F,
      (g : Matrix (Fin 2) (Fin 2) F) * X = (g : Matrix (Fin 2) (Fin 2) F) * Y → X = Y := by
    intro X Y hXY
    have := congrArg (fun Z => ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Z) hXY
    simpa [← Matrix.mul_assoc] using this
  have hr : ∀ X Y : Matrix (Fin 2) (Fin 2) F,
      X * (g : Matrix (Fin 2) (Fin 2) F) = Y * (g : Matrix (Fin 2) (Fin 2) F) → X = Y := by
    intro X Y hXY
    have := congrArg (fun Z => Z * ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) hXY
    simpa [Matrix.mul_assoc] using this
  rw [SpecialLinearGroup.mem_center_iff, SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr2, hrM⟩
    have hX : (m : Matrix (Fin 2) (Fin 2) R).map (a.comp σ) = scalar (Fin 2) (a r) := by
      apply hr
      rw [← h, ← hrM, map_scalar_eq, g_comm_scalar]
    obtain ⟨x, hx, hmx⟩ := scalar_of_map (a.comp σ) (ha.comp hσ) _ _ hX
    refine ⟨x, ?_, hmx.symm⟩
    apply ha.comp hσ
    simp only [Fintype.card_fin] at hr2 ⊢
    show (a.comp σ) (x ^ 2) = (a.comp σ) 1
    rw [map_pow, hx, ← map_pow, hr2, map_one, map_one]
  · rintro ⟨x, hx2, hxm⟩
    have hX : (M : Matrix (Fin 2) (Fin 2) A).map a = scalar (Fin 2) (a.comp σ x) := by
      apply hl
      rw [h, ← hxm, map_scalar_eq, g_comm_scalar]
    obtain ⟨r, hr, hMr⟩ := scalar_of_map a ha _ _ hX
    refine ⟨r, ?_, hMr.symm⟩
    apply ha
    simp only [Fintype.card_fin] at hx2 ⊢
    rw [map_pow, hr, RingHom.comp_apply, ← map_pow, ← map_pow, hx2, map_one, map_one]

/-- `proj M = 1` iff `M` is central in `SL2 A`. -/
theorem proj_eq_one_iff (M : SL2 A) : PSL2.proj M = 1 ↔ M ∈ Subgroup.center (SL2 A) :=
  QuotientGroup.eq_one_iff (N := Subgroup.center (SL2 A)) M

/-- If `S ≤ SL(2, A)` is conjugated into `SL(2, R)` by `g`, then `proj S` embeds in `PSL(2, R)`. -/
theorem exists_injective_hom (ha : Function.Injective a) (hσ : Function.Injective σ)
    (S : Subgroup (SL2 A)) (hg : ∀ M ∈ S, ∃ m : SL2 R, Conj a σ g M m) :
    ∃ j : S.map (PSL2.proj : SL2 A →* PSL2 A) →* PSL2 R, Function.Injective j := by
  classical
  have hspec : ∀ M : S, Conj a σ g (M : SL2 A) (hg M M.2).choose := fun M => (hg M M.2).choose_spec
  let F' : S → SL2 R := fun M => (hg M M.2).choose
  let f : S →* SL2 R :=
    MonoidHom.mk' F' (fun M N => conj_unique ha hσ (hspec (M * N)) (conj_mul (hspec M) (hspec N)))
  let ψ : S →* PSL2 R := PSL2.proj.comp f
  let p : S →* S.map (PSL2.proj : SL2 A →* PSL2 A) := PSL2.proj.subgroupMap S
  have hp : Function.Surjective p := MonoidHom.subgroupMap_surjective _ _
  have key : ∀ M : S, p M = 1 ↔ ψ M = 1 := by
    intro M
    have h1 : p M = 1 ↔ PSL2.proj (M : SL2 A) = 1 := by
      rw [← Subtype.coe_inj]; rfl
    rw [h1, proj_eq_one_iff]
    show _ ↔ PSL2.proj (f M) = 1
    rw [proj_eq_one_iff]
    exact conj_center_iff ha hσ (hspec M)
  have hle : p.ker ≤ ψ.ker := fun M hM => (key M).1 hM
  refine ⟨MonoidHom.liftOfSurjective p hp ⟨ψ, hle⟩, ?_⟩
  rw [injective_iff_map_eq_one]
  intro y hy
  obtain ⟨M, rfl⟩ := hp y
  have : (MonoidHom.liftOfSurjective p hp ⟨ψ, hle⟩) (p M) = ψ M := by
    simp
  rw [this] at hy
  exact (key M).2 hy

end Descent

/-- For `Δ` generated by squares, `φ.range` is the projection of the subgroup of `SL2 R` generated by canonical squares `sq (φ x)`. -/
theorem range_eq_map_closure_sq {Δ R : Type} [Group Δ] [CommRing R]
    (hsq : Subgroup.closure {δ : Δ | ∃ g, δ = g ^ 2} = ⊤) (φ : Δ →* PSL2 R) :
    φ.range = (Subgroup.closure (Set.range fun x => PSL2.sq (φ x))).map
      (PSL2.proj : SL2 R →* PSL2 R) := by
  have himg : φ '' {δ : Δ | ∃ g, δ = g ^ 2} =
      (PSL2.proj : SL2 R →* PSL2 R) '' Set.range (fun x => PSL2.sq (φ x)) := by
    ext y
    simp only [Set.mem_image, Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨δ, ⟨x, hx⟩, rfl⟩
      refine ⟨PSL2.sq (φ x), ⟨x, rfl⟩, ?_⟩
      rw [PSL2.proj_sq, ← map_pow, hx]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x ^ 2, ⟨x, rfl⟩, ?_⟩
      rw [PSL2.proj_sq, map_pow]
  rw [MonoidHom.map_closure, MonoidHom.range_eq_map, ← hsq, MonoidHom.map_closure, himg]

end AbsoluteProfiniteRigidity.Submission.D1
