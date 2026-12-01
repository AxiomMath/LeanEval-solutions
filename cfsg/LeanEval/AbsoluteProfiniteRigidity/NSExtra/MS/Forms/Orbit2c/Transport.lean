module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2c.Std
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Reduce
public import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# O2c: transport to the standard model

BLUEPRINT-MSForms.md §3, node O2c (`comm2c_orbits_sesq`, `comm2c_orbits_quad`; centre scalar,
commutant a matrix algebra `Z₀ ≅ M_m(K)`, `V = U ⊗ W`, `B = B_U ⊗ B_W`;
`quad_forms_class_bound2c_of_std`).  A subalgebra `Z₀ ≤ M_ι(K)` isomorphic to `M_m(K)` with
`m · k = |ι|` is the image of `stdAlg m k = {A ⊗ 1}` under a linear isomorphism
`φ : K^ι ≃ K^{Fin m × Fin k}` (reindex along `ι ≃ Fin m × Fin k`, then Skolem–Noether
`glConj_of_matrix_equiv`).  Forms and normalisers are transported along `φ`, so that the class
bound for the standard model (`Std.lean`, `Quad.lean`) carries over to an arbitrary `Z₀`.

## Main definitions
* `pullForm P B`: pull back a sesquilinear form along a rectangular matrix.

## Main results
* `glConj_of_matrix_equiv`: two subalgebras of `M_ι(K)` isomorphic to the same `M_m(K)` are
  `GL`-conjugate (Skolem–Noether).
* `exists_stdAlg_transport`: mutually inverse `P, P'` with `stdAlg m k = P Z₀ P'`.
* `transport_core`, `transport_mem_normSet`: transport of form classes and of normaliser membership.
* `forms_class_bound2c_of_std_gen`, `forms_class_bound2c_of_std`, `forms_class_bound2c_of_std_symm`:
  the `≤ 16` class bound for `Z₀ ≅ M_m(K)` from the one for `stdAlg m k`.

Literature: Skolem–Noether theorem; Aschbacher, Invent. Math. 76 (1984) and Kleidman–Liebeck, Ch. 4
(tensor-product family `𝒞₄`); Nikolov–Segal, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- Two subalgebras of `M_ι(K)` that are both `K`-isomorphic to the same matrix algebra
`M_m(K)` are `GL`-conjugate (Skolem–Noether). -/
theorem glConj_of_matrix_equiv {m : ℕ} {Z C : Subalgebra K (Matrix ι ι K)}
    (e : Z ≃ₐ[K] Matrix (Fin m) (Fin m) K) (e' : C ≃ₐ[K] Matrix (Fin m) (Fin m) K) :
    GLConj Z C := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, ?_⟩
    ext X
    have hX : X = 0 := Subsingleton.elim _ _
    subst hX
    exact ⟨fun _ => ⟨0, Z.zero_mem, Subsingleton.elim _ _⟩, fun _ => C.zero_mem⟩
  have hm : 0 < m := by
    by_contra h0
    have h0 : m = 0 := by omega
    subst h0
    haveI : Subsingleton (Matrix (Fin 0) (Fin 0) K) := inferInstance
    haveI : Subsingleton Z := e.toEquiv.subsingleton
    have : (1 : Matrix ι ι K) = 0 := congrArg Subtype.val (Subsingleton.elim (1 : Z) 0)
    obtain ⟨i⟩ := hι
    have := congrFun (congrFun this i) i
    simp at this
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Algebra.IsCentral K (Matrix (Fin m) (Fin m) K) := inferInstance
  obtain ⟨u, hu⟩ := TauCeti.skolemNoether K (A := Matrix ι ι K) (B := Matrix (Fin m) (Fin m) K)
    (Z.val.comp e.symm.toAlgHom) (C.val.comp e'.symm.toAlgHom)
  refine ⟨u, ?_⟩
  ext X
  constructor
  · intro hX
    refine ⟨(e.symm (e' ⟨X, hX⟩) : Matrix ι ι K), (e.symm (e' ⟨X, hX⟩)).2, ?_⟩
    have := (hu (e' ⟨X, hX⟩)).symm
    simpa using this
  · rintro ⟨Y, hY, rfl⟩
    have := hu (e ⟨Y, hY⟩)
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgEquiv.coe_algHom,
      AlgEquiv.symm_apply_apply, Subalgebra.val_apply] at this
    show (u : Matrix ι ι K) * Y * (↑u⁻¹ : Matrix ι ι K) ∈ C
    rw [← this]
    exact (e'.symm (e ⟨Y, hY⟩)).2

section Core

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Pull a sesquilinear form on `S → K` back along `P : Matrix S ι K`. -/
noncomputable def pullForm {σ : K →+* K} (P : Matrix S ι K) (B : (S → K) →ₗ[K] (S → K) →ₛₗ[σ] K) :
    (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K :=
  LinearMap.mk₂'ₛₗ (RingHom.id K) σ (fun u v => B (P *ᵥ u) (P *ᵥ v))
    (fun u w v => by simp [Matrix.mulVec_add])
    (fun c u v => by simp [Matrix.mulVec_smul])
    (fun u v w => by simp [Matrix.mulVec_add])
    (fun c u v => by simp [Matrix.mulVec_smul])

/-- `pullForm P B u v = B (P *ᵥ u) (P *ᵥ v)`. -/
theorem pullForm_apply {σ : K →+* K} (P : Matrix S ι K) (B : (S → K) →ₗ[K] (S → K) →ₛₗ[σ] K)
    (u v : ι → K) : pullForm P B u v = B (P *ᵥ u) (P *ᵥ v) := rfl

/-- Pulling back an alternating or hermitian form along any matrix gives an alternating or hermitian
form. -/
theorem pullForm_isAltOrHerm {σ : K →+* K} {ι' : Type} [Fintype ι'] (P : Matrix ι' ι K)
    {B : (ι' → K) →ₗ[K] (ι' → K) →ₛₗ[σ] K} (hB : IsAltOrHerm σ B) :
    IsAltOrHerm σ (pullForm P B) := by
  rcases hB with ⟨h, hu⟩ | ⟨h, hi, hh⟩
  · exact Or.inl ⟨h, fun u => hu _⟩
  · exact Or.inr ⟨h, hi, fun u v => hh _ _⟩

/-- Transport of the form classes along an invertible rectangular matrix pair. -/
theorem transport_core {σ : K →+* K}
    (Kf : ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι'],
      ((ι' → K) →ₗ[K] (ι' → K) →ₛₗ[σ] K) → Prop)
    {Z₀ : Subalgebra K (Matrix ι ι K)}
    {W : Subalgebra K (Matrix S S K)} (P : Matrix S ι K) (P' : Matrix ι S K)
    (hKP : ∀ B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K, Kf B → Kf (pullForm P' B))
    (hKP' : ∀ B : (S → K) →ₗ[K] (S → K) →ₛₗ[σ] K, Kf B → Kf (pullForm P B))
    (h1 : P * P' = 1) (h2 : P' * P = 1)
    (hW : ∀ X', X' ∈ W ↔ ∃ X ∈ Z₀, X' = P * X * P') 
    (R₀ : Set ((S → K) →ₗ[K] (S → K) →ₛₗ[σ] K)) (hfin : R₀.Finite)
    (hR : ∀ B₁ : (S → K) →ₗ[K] (S → K) →ₛₗ[σ] K, Kf B₁ →
        KeyThm.T1.ClassNum.NondegOn B₁ ⊤ → IsStarStable B₁ W →
        ∃ B₂ ∈ R₀, ∃ n ∈ normSet (W : Set (Matrix S S K)), ∀ a b,
          B₁ a b = B₂ ((n : Matrix S S K) *ᵥ a) ((n : Matrix S S K) *ᵥ b)) :
    ∃ R : Set ((ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K), Nat.card R ≤ Nat.card R₀ ∧
      ∀ B' : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K, Kf B' → KeyThm.T1.ClassNum.NondegOn B' ⊤ →
        IsStarStable B' Z₀ →
        ∃ B'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ u v,
          B' u v = B'' ((n : Matrix ι ι K) *ᵥ u) ((n : Matrix ι ι K) *ᵥ v) := by
  have back : ∀ Y : Matrix ι ι K, P' * (P * Y * P') * P = Y := fun Y => by
    calc P' * (P * Y * P') * P = (P' * P) * Y * (P' * P) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [h2]; simp
  have fwd : ∀ Y : Matrix S S K, P * (P' * Y * P) * P' = Y := fun Y => by
    calc P * (P' * Y * P) * P' = (P * P') * Y * (P * P') := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [h1]; simp
  have hPP : ∀ u : S → K, P *ᵥ (P' *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hP'P : ∀ u : ι → K, P' *ᵥ (P *ᵥ u) = u := fun u => by
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  refine ⟨pullForm P '' R₀, ?_, ?_⟩
  · rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_image_le hfin
  · intro B' hB' hnd hst
    set B₁ : (S → K) →ₗ[K] (S → K) →ₛₗ[σ] K := pullForm P' B' with hB₁
    have hB₁alt : Kf B₁ := hKP B' hB'
    have hB₁nd : KeyThm.T1.ClassNum.NondegOn B₁ ⊤ := by
      intro u _ hu
      have : P' *ᵥ u = 0 := by
        refine hnd _ trivial fun w _ => ?_
        have := hu (P *ᵥ w) trivial
        simp only [hB₁, pullForm_apply, hP'P] at this
        exact this
      rw [← hPP u, this, Matrix.mulVec_zero]
    have hB₁st : IsStarStable B₁ W := by
      intro X' hX'
      obtain ⟨X, hX, rfl⟩ := (hW X').1 hX'
      obtain ⟨Y, hY, hXY⟩ := hst X hX
      refine ⟨P * Y * P', (hW _).2 ⟨Y, hY, rfl⟩, fun a b => ?_⟩
      rw [hB₁, pullForm_apply, pullForm_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have e1 : P' *ᵥ (P *ᵥ (X *ᵥ (P' *ᵥ a))) = X *ᵥ (P' *ᵥ a) := hP'P _
      have e2 : P' *ᵥ (P *ᵥ (Y *ᵥ (P' *ᵥ b))) = Y *ᵥ (P' *ᵥ b) := hP'P _
      rw [e1, e2]
      exact hXY _ _
    obtain ⟨B₂, hB₂, n, hn, hB⟩ := hR B₁ hB₁alt hB₁nd hB₁st
    have key : ∀ A B : Matrix S S K, A * B = 1 → P' * A * P * (P' * B * P) = 1 := by
      intro A B h
      calc P' * A * P * (P' * B * P) = P' * A * (P * P') * B * P := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h1, Matrix.mul_one, Matrix.mul_assoc P' A B, h, Matrix.mul_one, h2]
    let u : GL ι K := ⟨P' * (n : Matrix S S K) * P, P' * ((n⁻¹ : GL S K) : Matrix S S K) * P,
      key _ _ (Units.mul_inv n), key _ _ (Units.inv_mul n)⟩
    have hu : (u : Matrix ι ι K) = P' * (n : Matrix S S K) * P := rfl
    have hu' : ((u⁻¹ : GL ι K) : Matrix ι ι K) = P' * ((n⁻¹ : GL S K) : Matrix S S K) * P := rfl
    refine ⟨pullForm P B₂, ⟨B₂, hB₂, rfl⟩, u, ?_, fun x y => ?_⟩
    · intro X
      have hnW := hn
      have hnW' : ∀ X', X' ∈ (W : Set (Matrix S S K)) ↔
          (n : Matrix S S K) * X' * ((n⁻¹ : GL S K) : Matrix S S K) ∈ (W : Set (Matrix S S K)) :=
        hnW
      simp only [SetLike.mem_coe]
      rw [hu, hu']
      constructor
      · intro hX
        have h3 : P * X * P' ∈ W := (hW _).2 ⟨X, hX, rfl⟩
        have h4 := (hnW' _).1 h3
        obtain ⟨Y, hY, hYe⟩ := (hW _).1 h4
        have : P' * (n : Matrix S S K) * P * X * (P' * ((n⁻¹ : GL S K) : Matrix S S K) * P) = Y := by
          rw [← back Y, ← hYe]; simp only [Matrix.mul_assoc]
        rw [this]; exact hY
      · intro hY
        have h3 : P * (P' * (n : Matrix S S K) * P * X *
            (P' * ((n⁻¹ : GL S K) : Matrix S S K) * P)) * P' ∈ W := (hW _).2 ⟨_, hY, rfl⟩
        have h4 : (n : Matrix S S K) * (P * X * P') * ((n⁻¹ : GL S K) : Matrix S S K) ∈ W := by
          convert h3 using 1
          calc (n : Matrix S S K) * (P * X * P') * ((n⁻¹ : GL S K) : Matrix S S K)
              = (P * P') * (n : Matrix S S K) * P * X * P' * ((n⁻¹ : GL S K) : Matrix S S K)
                  * (P * P') := by rw [h1]; simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
        obtain ⟨X₀, hX₀, hXe⟩ := (hW _).1 ((hnW' _).2 h4)
        have : X = X₀ := by rw [← back X, hXe, back]
        rw [this]; exact hX₀
    · rw [hu, pullForm_apply]
      simp only [← Matrix.mulVec_mulVec, hPP]
      have := hB (P *ᵥ x) (P *ᵥ y)
      simp only [hB₁, pullForm_apply, hP'P] at this
      exact this
/-- **Transport of `Z₀ ≅ M_m(K)` to the standard algebra**: for `m k = |ι|` there are mutually
inverse rectangular matrices `P, P'` with `stdAlg m k = P Z₀ P'`. -/
theorem exists_stdAlg_transport [Nonempty ι] {Z₀ : Subalgebra K (Matrix ι ι K)} {m k : ℕ}
    (hmk : m * k = Fintype.card ι) (e : Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K) :
    ∃ (P : Matrix (Fin m × Fin k) ι K) (P' : Matrix ι (Fin m × Fin k) K),
      P * P' = 1 ∧ P' * P = 1 ∧
      ∀ X', X' ∈ stdAlg (K := K) m k ↔ ∃ X ∈ Z₀, X' = P * X * P' := by
  classical
  have hpos : 0 < m * k := hmk ▸ Fintype.card_pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
  let f : ι ≃ Fin m × Fin k := Fintype.equivOfCardEq (by simp [hmk])
  let ρ := Matrix.reindexAlgEquiv K K f
  let Z₁ : Subalgebra K (Matrix (Fin m × Fin k) (Fin m × Fin k) K) := Z₀.map (ρ : _ →ₐ[K] _)
  let e₁ : Z₁ ≃ₐ[K] Matrix (Fin m) (Fin m) K := (AlgEquiv.subalgebraMap ρ Z₀).symm.trans e
  have hstd : stdAlg (K := K) m k = (kronOneAlg (K := K) m k).range := by
    ext X
    constructor <;> rintro ⟨A, rfl⟩ <;> exact ⟨A, rfl⟩
  let e₂ : stdAlg (K := K) m k ≃ₐ[K] Matrix (Fin m) (Fin m) K :=
    (Subalgebra.equivOfEq _ _ hstd).trans (AlgEquiv.ofInjective _ (kronOneAlg_injective hk)).symm
  obtain ⟨g, hg⟩ := glConj_of_matrix_equiv e₁ e₂
  let Pm : Matrix (Fin m × Fin k) ι K := (1 : Matrix ι ι K).submatrix f.symm id
  let Pm' : Matrix ι (Fin m × Fin k) K := (1 : Matrix ι ι K).submatrix id f.symm
  have hPm1 : Pm * Pm' = 1 := by
    ext s t
    simp [Pm, Pm', Matrix.mul_apply, Matrix.one_apply]
  have hPm2 : Pm' * Pm = 1 := by
    ext i j
    simp [Pm, Pm', Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq]
  have hPmρ : ∀ X : Matrix ι ι K, Pm * X * Pm' = ρ X := by
    intro X
    ext s t
    simp [Pm, Pm', ρ, Matrix.mul_apply, Matrix.one_apply, Matrix.reindexAlgEquiv_apply]
  let G : Matrix (Fin m × Fin k) (Fin m × Fin k) K := g
  let Gi : Matrix (Fin m × Fin k) (Fin m × Fin k) K := ((g⁻¹ : GL (Fin m × Fin k) K) : Matrix (Fin m × Fin k) (Fin m × Fin k) K)
  have hGGi : G * Gi = 1 := Units.mul_inv g
  have hGiG : Gi * G = 1 := Units.inv_mul g
  let P : Matrix (Fin m × Fin k) ι K := G * Pm
  let P' : Matrix ι (Fin m × Fin k) K := Pm' * Gi
  have h1 : P * P' = 1 := by
    calc P * P' = G * (Pm * Pm') * Gi := by
          simp only [P, P', Matrix.mul_assoc]
      _ = 1 := by rw [hPm1, Matrix.mul_one]; exact hGGi
  have h2 : P' * P = 1 := by
    calc P' * P = Pm' * (Gi * G) * Pm := by
          simp only [P, P', Matrix.mul_assoc]
      _ = 1 := by rw [hGiG, Matrix.mul_one]; exact hPm2
  have hPXP : ∀ X, P * X * P' = G * ρ X * Gi := fun X => by
    rw [← hPmρ]; simp only [P, P', Matrix.mul_assoc]
  have hW : ∀ X', X' ∈ stdAlg (K := K) m k ↔ ∃ X ∈ Z₀, X' = P * X * P' := by
    intro X'
    have hX' : X' ∈ ((stdAlg (K := K) m k : Subalgebra K _) : Set _) ↔ X' ∈ conjSet g Z₁ := by
      rw [hg]
    constructor
    · intro h
      obtain ⟨Y, hY, rfl⟩ := hX'.1 h
      obtain ⟨X, hX, rfl⟩ := hY
      refine ⟨X, hX, ?_⟩
      exact (hPXP X).symm
    · rintro ⟨X, hX, rfl⟩
      refine hX'.2 ⟨ρ X, ⟨X, hX, rfl⟩, ?_⟩
      exact (hPXP X).symm
  exact ⟨P, P', h1, h2, hW⟩

end Core

/-- Transport of normaliser membership along `P, P'` (extracted from `transport_core`). -/
theorem transport_mem_normSet {S : Type} [Fintype S] [DecidableEq S]
    {Z₀ : Subalgebra K (Matrix ι ι K)}
    {W : Subalgebra K (Matrix S S K)} (P : Matrix S ι K) (P' : Matrix ι S K)
    (h1 : P * P' = 1) (h2 : P' * P = 1)
    (hW : ∀ X', X' ∈ W ↔ ∃ X ∈ Z₀, X' = P * X * P')
    (n : GL S K) (hn : n ∈ normSet (W : Set (Matrix S S K))) (u : GL ι K)
    (hu : (u : Matrix ι ι K) = P' * (n : Matrix S S K) * P)
    (hu' : ((u⁻¹ : GL ι K) : Matrix ι ι K) = P' * ((n⁻¹ : GL S K) : Matrix S S K) * P) :
    u ∈ normSet (Z₀ : Set (Matrix ι ι K)) := by
  have back : ∀ Y : Matrix ι ι K, P' * (P * Y * P') * P = Y := fun Y => by
    calc P' * (P * Y * P') * P = (P' * P) * Y * (P' * P) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [h2]; simp
  intro X
  have hnW := hn
  have hnW' : ∀ X', X' ∈ (W : Set (Matrix S S K)) ↔
      (n : Matrix S S K) * X' * ((n⁻¹ : GL S K) : Matrix S S K) ∈ (W : Set (Matrix S S K)) :=
    hnW
  simp only [SetLike.mem_coe]
  rw [hu, hu']
  constructor
  · intro hX
    have h3 : P * X * P' ∈ W := (hW _).2 ⟨X, hX, rfl⟩
    have h4 := (hnW' _).1 h3
    obtain ⟨Y, hY, hYe⟩ := (hW _).1 h4
    have : P' * (n : Matrix S S K) * P * X * (P' * ((n⁻¹ : GL S K) : Matrix S S K) * P) = Y := by
      rw [← back Y, ← hYe]; simp only [Matrix.mul_assoc]
    rw [this]; exact hY
  · intro hY
    have h3 : P * (P' * (n : Matrix S S K) * P * X *
        (P' * ((n⁻¹ : GL S K) : Matrix S S K) * P)) * P' ∈ W := (hW _).2 ⟨_, hY, rfl⟩
    have h4 : (n : Matrix S S K) * (P * X * P') * ((n⁻¹ : GL S K) : Matrix S S K) ∈ W := by
      convert h3 using 1
      calc (n : Matrix S S K) * (P * X * P') * ((n⁻¹ : GL S K) : Matrix S S K)
          = (P * P') * (n : Matrix S S K) * P * X * P' * ((n⁻¹ : GL S K) : Matrix S S K)
              * (P * P') := by rw [h1]; simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    obtain ⟨X₀, hX₀, hXe⟩ := (hW _).1 ((hnW' _).2 h4)
    have : X = X₀ := by rw [← back X, hXe, back]
    rw [this]; exact hX₀

/-- **Form classes for `Z₀ ≅ M_m(K)`, `m k = |ι|`**: a class bound of `≤ 16` for the standard model
`stdAlg m k` (for any property `Kf` of forms stable under `pullForm`) transports along the
isomorphism `Z₀ ↔ stdAlg m k` of `exists_stdAlg_transport` to the same bound for `Z₀`. -/
theorem forms_class_bound2c_of_std_gen {σ : K →+* K}
    (Kf : ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι'],
      ((ι' → K) →ₗ[K] (ι' → K) →ₛₗ[σ] K) → Prop)
    (hpull : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      (P : Matrix ι₂ ι₁ K) (B : (ι₂ → K) →ₗ[K] (ι₂ → K) →ₛₗ[σ] K), Kf B → Kf (pullForm P B))
    {Z₀ : Subalgebra K (Matrix ι ι K)} {m k : ℕ}
    (hforms : ∃ R : Set ((Fin m × Fin k → K) →ₗ[K] (Fin m × Fin k → K) →ₛₗ[σ] K), Nat.card R ≤ 16 ∧
      ∀ B' : (Fin m × Fin k → K) →ₗ[K] (Fin m × Fin k → K) →ₛₗ[σ] K, Kf B' →
        KeyThm.T1.ClassNum.NondegOn B' ⊤ → IsStarStable B' (stdAlg m k) →
        ∃ B'' ∈ R, ∃ n ∈ normSet ((stdAlg m k : Subalgebra K _) :
          Set (Matrix (Fin m × Fin k) (Fin m × Fin k) K)), ∀ u v,
          B' u v = B'' ((n : Matrix _ _ K) *ᵥ u) ((n : Matrix _ _ K) *ᵥ v))
    (hmk : m * k = Fintype.card ι) (e : Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K) :
    ∃ R : Set ((ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K), Nat.card R ≤ 16 ∧
      ∀ B' : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K, Kf B' → KeyThm.T1.ClassNum.NondegOn B' ⊤ →
        IsStarStable B' Z₀ →
        ∃ B'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ u v,
          B' u v = B'' ((n : Matrix ι ι K) *ᵥ u) ((n : Matrix ι ι K) *ᵥ v) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨{0}, by simp, fun B' _ _ _ => ⟨0, rfl, 1, (normSet _).one_mem, fun u v => ?_⟩⟩
    have hu : u = 0 := Subsingleton.elim _ _
    have hv : v = 0 := Subsingleton.elim _ _
    subst hu hv
    simp
  haveI := hι
  obtain ⟨P, P', h1, h2, hW⟩ := exists_stdAlg_transport (Z₀ := Z₀) hmk e
  obtain ⟨R₀, hR₀, hcl⟩ := hforms
  have hfin : R₀.Finite := by
    haveI : Finite ((Fin m × Fin k → K) →ₗ[K] (Fin m × Fin k → K) →ₛₗ[σ] K) :=
      Finite.of_injective (fun B => gram B) fun B B' h => LinearMap.ext fun u => LinearMap.ext fun v => by
        have h' : gram B = gram B' := h
        rw [sesq_eq_gram B, sesq_eq_gram B', h']
    exact Set.toFinite R₀
  obtain ⟨R, hR, h⟩ := transport_core Kf (Z₀ := Z₀) (W := stdAlg (K := K) m k) P P'
    (fun B hB => hpull P' B hB) (fun B hB => hpull P B hB) h1 h2 hW R₀ hfin
    (fun B₁ a b c => hcl B₁ a b c)
  exact ⟨R, hR.trans hR₀, h⟩

/-- Alternating-or-hermitian instance of `forms_class_bound2c_of_std_gen`. -/
theorem forms_class_bound2c_of_std {σ : K →+* K} {Z₀ : Subalgebra K (Matrix ι ι K)} {m k : ℕ}
    (hmk : m * k = Fintype.card ι) (e : Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K) :
    ∃ R : Set ((ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K), Nat.card R ≤ 16 ∧
      ∀ B' : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K, IsAltOrHerm σ B' → KeyThm.T1.ClassNum.NondegOn B' ⊤ →
        IsStarStable B' Z₀ →
        ∃ B'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ u v,
          B' u v = B'' ((n : Matrix ι ι K) *ᵥ u) ((n : Matrix ι ι K) *ᵥ v) :=
  forms_class_bound2c_of_std_gen (fun {ι'} [Fintype ι'] [DecidableEq ι'] B => IsAltOrHerm σ B)
    (fun P B hB => pullForm_isAltOrHerm P hB) (std_forms_class_bound (K := K) m k σ) hmk e

/-- Symmetric (`σ = id`) instance of `forms_class_bound2c_of_std_gen`. -/
theorem forms_class_bound2c_of_std_symm {Z₀ : Subalgebra K (Matrix ι ι K)} {m k : ℕ}
    (hmk : m * k = Fintype.card ι) (e : Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K) :
    ∃ R : Set ((ι → K) →ₗ[K] (ι → K) →ₛₗ[RingHom.id K] K), Nat.card R ≤ 16 ∧
      ∀ B' : (ι → K) →ₗ[K] (ι → K) →ₛₗ[RingHom.id K] K, (∀ u v, B' v u = B' u v) →
        KeyThm.T1.ClassNum.NondegOn B' ⊤ → IsStarStable B' Z₀ →
        ∃ B'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ u v,
          B' u v = B'' ((n : Matrix ι ι K) *ᵥ u) ((n : Matrix ι ι K) *ᵥ v) :=
  forms_class_bound2c_of_std_gen
    (fun {ι'} [Fintype ι'] [DecidableEq ι'] (B : (ι' → K) →ₗ[K] (ι' → K) →ₛₗ[RingHom.id K] K) =>
      ∀ u v, B v u = B u v)
    (fun P B hB u v => by simp only [pullForm_apply]; exact hB _ _)
    (std_forms_class_bound_symm (K := K) m k) hmk e

end NikolovSegal.MS.Forms
