module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.OrbitDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Reduce
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2a.Forms
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2c.Transport
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Orbit2c.Quad
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Scheme2cAlg
public import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Orbit count O2c: tensor decompositions

`BLUEPRINT-MSForms.md` §3.  If the commutant `C` of a semisimple isometry group has scalar centre
and is not scalar, `C ≅ M_m(K)` (Wedderburn; finite division rings are fields) and `V ≅ U ⊗ W`
with `C = 1 ⊗ End W`; `C` is stable under the adjoint involution, so the form is `B_U ⊗ B_W`
with nondegenerate `B_U, B_W` of complementary kinds (cf. the random generation development `TensorFormClass.lean`:
`factor_nondeg_symm_or_alt`, `exists_reps`, `exists_isometry_of_equiv`).  Up to isometry this is
determined by `m` and the kinds/types of the factors: `≤ 16 (n+1)` orbits.

Main results: `comm2c_orbits_sesq`, `comm2c_orbits_quad` (with the char. 2 quadratic case handled
via `Orbit2c/QuadCore.lean` and `Orbit2c/Transport.lean`).  Corresponds to Aschbacher class C4
(tensor products, Kleidman–Liebeck ch. 4).  `TensorFormClass.lean` is in `NSExtra/ClassicalForms/`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- The commutant of a semisimple `H` with scalar centre of the commutant is a matrix algebra
`M_m(K)` with `m ≤ n`. -/
theorem commutant_equiv_matrix {H : Subgroup (GL ι K)} (hss : IsSemisimpleRep H)
    (hZ : IsScalarAlg (commCenter H)) (hnon : ¬ IsScalarCommutant H) :
    ∃ m k : ℕ, m ≤ Fintype.card ι ∧ m * k = Fintype.card ι ∧
      Nonempty (commutant H ≃ₐ[K] Matrix (Fin m) (Fin m) K) := by
  by_cases htop : commutant H = ⊤
  · refine ⟨Fintype.card ι, 1, le_rfl, mul_one _, ⟨?_⟩⟩
    refine (Subalgebra.equivOfEq _ _ htop).trans (Subalgebra.topEquiv.trans ?_)
    exact Matrix.reindexAlgEquiv K K (Fintype.equivFin ι)
  · obtain ⟨k, k', hkk, ⟨e⟩, -⟩ := commutant_matrix_structure hss hZ hnon htop
    refine ⟨k, k', ?_, hkk, ⟨e⟩⟩
    rcases Nat.eq_zero_or_pos k' with h0 | h0
    · subst h0
      have hn : Fintype.card ι = 0 := by simpa using hkk.symm
      haveI : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn
      exact absurd (eq_top_iff.2 fun X _ => by
        rw [Subsingleton.elim X 0]; exact Subalgebra.zero_mem _) htop
    · rw [← hkk]; exact Nat.le_mul_of_pos_right _ h0

/-- **`GL`-classes of the 2c commutants** (no form involved).  If `H ≤ GL ι K` is semisimple with
scalar centre of the commutant and non-scalar commutant `C`, then `C ≅ M_m(K)` with `m ≤ n`
(Wedderburn) and any two such subalgebras are `GL`-conjugate (Skolem–Noether,
`glConj_of_matrix_equiv`).  Hence `≤ n + 1` classes. -/
theorem exists_glClassReps2c :
    ∃ R₀ : Set (Subalgebra K (Matrix ι ι K)), Nat.card R₀ ≤ Fintype.card ι + 1 ∧
      ∀ C : Subalgebra K (Matrix ι ι K),
        (∃ H : Subgroup (GL ι K), IsSemisimpleRep H ∧ IsScalarAlg (commCenter H) ∧
          ¬ IsScalarCommutant H ∧ C = commutant H) → ∃ Z₀ ∈ R₀, GLConj Z₀ C := by
  classical
  let f : Fin (Fintype.card ι + 1) → Subalgebra K (Matrix ι ι K) := fun m =>
    if h : ∃ C : Subalgebra K (Matrix ι ι K), Nonempty (C ≃ₐ[K] Matrix (Fin m) (Fin m) K)
    then h.choose else ⊥
  refine ⟨Set.range f, ?_, ?_⟩
  · calc Nat.card (Set.range f) ≤ Nat.card (Fin (Fintype.card ι + 1)) :=
          Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
      _ = _ := by simp
  · rintro C ⟨H, hss, hZ, hnon, rfl⟩
    obtain ⟨m, k, hm, -, ⟨e⟩⟩ := commutant_equiv_matrix hss hZ hnon
    have hex : ∃ C : Subalgebra K (Matrix ι ι K), Nonempty (C ≃ₐ[K] Matrix (Fin m) (Fin m) K) :=
      ⟨_, ⟨e⟩⟩
    refine ⟨f ⟨m, Nat.lt_succ_of_le hm⟩, ⟨_, rfl⟩, ?_⟩
    have hf : f ⟨m, Nat.lt_succ_of_le hm⟩ = hex.choose := dif_pos hex
    rw [hf]
    obtain ⟨e₀⟩ := hex.choose_spec
    exact glConj_of_matrix_equiv e₀ e

/-- Conjugation by `g` as an algebra automorphism of matrices. -/
def conjAlgEquiv (g : GL ι K) : Matrix ι ι K ≃ₐ[K] Matrix ι ι K :=
  AlgEquiv.ofAlgHom (conjAlgHom g) (conjAlgHom g⁻¹)
    (by
      ext X : 1
      simp only [AlgHom.comp_apply, conjAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, AlgHom.id_apply, inv_inv]
      calc (g : Matrix ι ι K) * ((↑g⁻¹ : Matrix ι ι K) * X * (g : Matrix ι ι K)) * (↑g⁻¹ : Matrix ι ι K)
          = ((g * g⁻¹ : GL ι K) : Matrix ι ι K) * X * ((g * g⁻¹ : GL ι K) : Matrix ι ι K) := by
            simp only [Units.val_mul, mul_assoc]
        _ = X := by simp)
    (by
      ext X : 1
      simp only [AlgHom.comp_apply, conjAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, AlgHom.id_apply, inv_inv]
      calc (↑g⁻¹ : Matrix ι ι K) * ((g : Matrix ι ι K) * X * (↑g⁻¹ : Matrix ι ι K)) * (g : Matrix ι ι K)
          = ((g⁻¹ * g : GL ι K) : Matrix ι ι K) * X * ((g⁻¹ * g : GL ι K) : Matrix ι ι K) := by
            simp only [Units.val_mul, mul_assoc]
        _ = X := by simp)

/-- If `C = h Z₀ h⁻¹` as sets then `Z₀ ≅ C` as algebras. -/
theorem nonempty_algEquiv_of_conjSet {Z₀ C : Subalgebra K (Matrix ι ι K)} {h : GL ι K}
    (hh : (C : Set (Matrix ι ι K)) = conjSet h Z₀) : Nonempty (Z₀ ≃ₐ[K] C) := by
  have : Z₀.map (conjAlgEquiv h : Matrix ι ι K →ₐ[K] Matrix ι ι K) = C := by
    apply SetLike.coe_injective
    rw [Subalgebra.coe_map, hh]
    rfl
  exact ⟨(AlgEquiv.subalgebraMap (conjAlgEquiv h) Z₀).trans (Subalgebra.equivOfEq _ _ this)⟩

/-- The commutant of a group of isometries is stable under the adjoint involution. -/
theorem commutant_isStarStable {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {H : Subgroup (GL ι K)} (hH : H ≤ isomGL B) : IsStarStable B (commutant H) := by
  have hσ : Function.Bijective σ := by
    rcases hB with ⟨h, -⟩ | ⟨-, hi, -⟩
    · rw [h]; exact Function.bijective_id
    · exact Function.Involutive.bijective hi
  intro X hX
  obtain ⟨Y, hY⟩ := exists_adjoint hnd hσ X
  exact ⟨Y, IsAdj.mem_commutant hnd hσ.1 hH hX hY, hY⟩

/-- **Form classes for the tensor-type algebra `Z₀ ≅ M_m(K)`.**  The nondegenerate forms `B'` of
kind `σ` (alternating or hermitian) for which `Z₀` is stable under the adjoint form at most
`16` classes under `N_GL(Z₀)` (acting by `B' ↦ B'(n ·, n ·)`).

Proved from `Orbit2c/Transport.lean` (`forms_class_bound2c_of_std`) and `Orbit2c/Std.lean`
(`std_forms_class_bound` from `stdForm_gram_kron` and `kron_class_bound`). -/
theorem forms_class_bound2c {σ : K →+* K}
    {Z₀ : Subalgebra K (Matrix ι ι K)}
    (hZ₀ : ∃ m k : ℕ, m * k = Fintype.card ι ∧ Nonempty (Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K)) :
    ∃ R : Set ((ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K), Nat.card R ≤ 16 ∧
      ∀ B' : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K, IsAltOrHerm σ B' → KeyThm.T1.ClassNum.NondegOn B' ⊤ →
        IsStarStable B' Z₀ →
        ∃ B'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ u v,
          B' u v = B'' ((n : Matrix ι ι K) *ᵥ u) ((n : Matrix ι ι K) *ᵥ v) := by
  obtain ⟨m, k, hmk, ⟨e⟩⟩ := hZ₀
  exact forms_class_bound2c_of_std hmk e

/-- Conjugating an alternating or hermitian form by a matrix gives an alternating or hermitian form. -/
theorem conjForm_altOrHerm {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (g : Matrix ι ι K) : IsAltOrHerm σ (conjForm B g) := by
  rcases hB with ⟨h, hu⟩ | ⟨h, hi, hh⟩
  · exact Or.inl ⟨h, fun u => by rw [conjForm_apply]; exact hu _⟩
  · exact Or.inr ⟨h, hi, fun u v => by simp only [conjForm_apply]; exact hh _ _⟩

/-- Conjugating a nondegenerate form by an invertible matrix gives a nondegenerate form. -/
theorem conjForm_nondeg {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤) (g : GL ι K) :
    KeyThm.T1.ClassNum.NondegOn (conjForm B (g : Matrix ι ι K)) ⊤ := by
  intro u _ hu
  have : (g : Matrix ι ι K) *ᵥ u = 0 := by
    apply hnd _ trivial
    intro z _
    have := hu ((g⁻¹ : GL ι K) *ᵥ z) trivial
    rwa [conjForm_apply, gl_mulVec_inv_mulVec] at this
  have h2 := congrArg (fun x : ι → K => ((g⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ x) this
  simpa [gl_inv_mulVec_mulVec] using h2

/-- If `C` is the conjugate `h Z₀ h⁻¹` and is stable under the adjoint of `B`, then `Z₀` is stable under the adjoint of the conjugated form. -/
theorem conjForm_starStable {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    {Z₀ C : Subalgebra K (Matrix ι ι K)} {h : GL ι K}
    (hh : (C : Set (Matrix ι ι K)) = conjSet h Z₀) (hC : IsStarStable B C) :
    IsStarStable (conjForm B (h : Matrix ι ι K)) Z₀ := by
  intro X hX
  have hXC : (h : Matrix ι ι K) * X * (h⁻¹ : GL ι K) ∈ C := by
    have : (h : Matrix ι ι K) * X * (h⁻¹ : GL ι K) ∈ (C : Set (Matrix ι ι K)) := by
      rw [hh]; exact ⟨X, hX, rfl⟩
    exact this
  obtain ⟨Y, hY, hadj⟩ := hC _ hXC
  have hY' : Y ∈ (C : Set (Matrix ι ι K)) := hY
  rw [hh] at hY'
  obtain ⟨Y₀, hY₀, rfl⟩ := hY'
  refine ⟨Y₀, hY₀, fun u v => ?_⟩
  have e : ∀ (Z : Matrix ι ι K) (x : ι → K),
      ((h : Matrix ι ι K) * Z * ((h⁻¹ : GL ι K) : Matrix ι ι K)) *ᵥ ((h : Matrix ι ι K) *ᵥ x) =
        (h : Matrix ι ι K) *ᵥ (Z *ᵥ x) := by
    intro Z x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    simp [Matrix.mul_assoc]
  have := hadj ((h : Matrix ι ι K) *ᵥ u) ((h : Matrix ι ι K) *ᵥ v)
  beta_reduce at this
  rw [e, e] at this
  simpa only [conjForm_apply, Matrix.mulVec_mulVec] using this

/-- There are finitely many sesquilinear forms on `ι → K` when `K` is finite. -/
instance instFiniteSesq {σ : K →+* K} : Finite ((ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K) :=
  Finite.of_injective (fun B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K => gram B) fun B B' h =>
    LinearMap.ext fun u => LinearMap.ext fun v => by
    rw [sesq_eq_gram B, sesq_eq_gram B' u v]
    exact congrArg (fun G : Matrix ι ι K => u ⬝ᵥ (G *ᵥ fun j => σ (v j))) h

/-- An element of the normaliser set of `Z₀` fixes `Z₀` under conjugation. -/
theorem conjSet_eq_of_mem_normSet {Z₀ : Subalgebra K (Matrix ι ι K)} {n : GL ι K}
    (hn : n ∈ normSet (Z₀ : Set (Matrix ι ι K))) :
    (Z₀ : Set (Matrix ι ι K)) = conjSet n Z₀ := by
  ext Y
  constructor
  · intro hY
    refine ⟨(n⁻¹ : GL ι K) * Y * (n : Matrix ι ι K), ?_, ?_⟩
    · have := (hn ((n⁻¹ : GL ι K) * Y * (n : Matrix ι ι K))).2
      refine this ?_
      have e : (n : Matrix ι ι K) * ((n⁻¹ : GL ι K) * Y * (n : Matrix ι ι K)) * (n⁻¹ : GL ι K) = Y := by
        calc _ = ((n * n⁻¹ : GL ι K) : Matrix ι ι K) * Y * ((n * n⁻¹ : GL ι K) : Matrix ι ι K) := by
              simp only [Units.val_mul, mul_assoc]
          _ = Y := by simp
      rw [e]; exact hY
    · show (n : Matrix ι ι K) * ((n⁻¹ : GL ι K) * Y * (n : Matrix ι ι K)) * (n⁻¹ : GL ι K) = Y
      calc _ = ((n * n⁻¹ : GL ι K) : Matrix ι ι K) * Y * ((n * n⁻¹ : GL ι K) : Matrix ι ι K) := by
              simp only [Units.val_mul, mul_assoc]
          _ = Y := by simp
  · rintro ⟨X, hX, rfl⟩
    exact (hn X).1 hX

/-- **Form classes for a fixed `GL`-class of tensor-type algebras `Z₀ ≅ M_m(K)`**, sesquilinear
kind: reduction to `forms_class_bound2c`. -/
theorem exists_formClassReps2c {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    {Z₀ : Subalgebra K (Matrix ι ι K)}
    (hZ₀ : ∃ m k : ℕ, m * k = Fintype.card ι ∧ Nonempty (Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K)) :
    ∃ P : Set (GL ι K), Nat.card P ≤ 16 ∧
      ∀ (h : GL ι K) (C : Subalgebra K (Matrix ι ι K)),
        (C : Set (Matrix ι ι K)) = conjSet h Z₀ → IsStarStable B C →
        ∃ k ∈ P, ∃ g ∈ isomGL B, ∃ m : GL ι K,
          (Z₀ : Set (Matrix ι ι K)) = conjSet m Z₀ ∧ h = g * k * m := by
  classical
  obtain ⟨R, hR, hcl⟩ := forms_class_bound2c (σ := σ) hZ₀
  -- admissible `h`
  let Adm : GL ι K → Prop := fun h => ∃ C : Subalgebra K (Matrix ι ι K),
    (C : Set (Matrix ι ι K)) = conjSet h Z₀ ∧ IsStarStable B C
  have hadm : ∀ h, Adm h → ∃ r ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ u v,
      conjForm B (h : Matrix ι ι K) u v = r ((n : Matrix ι ι K) *ᵥ u) ((n : Matrix ι ι K) *ᵥ v) := by
    rintro h ⟨C, hh, hC⟩
    exact hcl _ (conjForm_altOrHerm hB _) (conjForm_nondeg hnd h) (conjForm_starStable hh hC)
  choose! r hr n hn hrn using hadm
  -- representative per `r ∈ R`
  let rep : R → GL ι K := fun ρ =>
    if hρ : ∃ h, Adm h ∧ r h = ρ.1 then hρ.choose else 1
  refine ⟨Set.range rep, ?_, ?_⟩
  · haveI : Finite R := Finite.of_injective (fun x : R => x.1) Subtype.val_injective
    exact (Finite.card_range_le rep).trans hR
  · rintro h C hh hC
    have hA : Adm h := ⟨C, hh, hC⟩
    have hρ : ∃ h', Adm h' ∧ r h' = r h := ⟨h, hA, rfl⟩
    let ρ : R := ⟨r h, hr h hA⟩
    have hk : Adm (rep ρ) ∧ r (rep ρ) = r h := by
      have : rep ρ = hρ.choose := dif_pos hρ
      rw [this]; exact hρ.choose_spec
    set k := rep ρ with hkdef
    refine ⟨k, ⟨ρ, rfl⟩, ?_⟩
    set m : GL ι K := (n k)⁻¹ * n h with hmdef
    have hmn : m ∈ normSet (Z₀ : Set (Matrix ι ι K)) :=
      (normSet (Z₀ : Set (Matrix ι ι K))).mul_mem ((normSet _).inv_mem (hn k hk.1)) (hn h hA)
    refine ⟨h * m⁻¹ * k⁻¹, ?_, m, conjSet_eq_of_mem_normSet hmn, by group⟩
    intro u v
    have e1 := hrn h hA
    have e2 := hrn k hk.1
    rw [hk.2] at e2
    have key : ∀ x y, B ((h : Matrix ι ι K) *ᵥ x) ((h : Matrix ι ι K) *ᵥ y) =
        B ((k : Matrix ι ι K) *ᵥ ((m : Matrix ι ι K) *ᵥ x)) ((k : Matrix ι ι K) *ᵥ ((m : Matrix ι ι K) *ᵥ y)) := by
      intro x y
      have a := e1 x y
      simp only [conjForm_apply] at a
      rw [a]
      have b := e2 ((m : Matrix ι ι K) *ᵥ x) ((m : Matrix ι ι K) *ᵥ y)
      simp only [conjForm_apply] at b
      rw [b]
      simp only [hmdef, Units.val_mul, ← Matrix.mulVec_mulVec]
      rw [gl_mulVec_inv_mulVec, gl_mulVec_inv_mulVec]
    have := key ((m⁻¹ * k⁻¹ : GL ι K) *ᵥ u) ((m⁻¹ * k⁻¹ : GL ι K) *ᵥ v)
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, gl_mulVec_inv_mulVec] at this ⊢
    exact this

/-- **O2c per `GL`-class, sesquilinear kind.**  For a fixed `GL`-class of tensor-type commutants
(`V ≅ U ⊗ W`, `C = End U ⊗ 1`), the members of `comm2c (isomGL B)` lie in `≤ 16` isometry orbits:
reduction to `exists_formClassReps2c`. -/
theorem comm2c_orbits_sesq_fixed {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤)
    (Z₀ : Subalgebra K (Matrix ι ι K)) :
    AlgOrbitBound (isomGL B) {C ∈ comm2c (isomGL B) | GLConj Z₀ C} 16 := by
  classical
  by_cases hne : ∃ C, C ∈ comm2c (isomGL B) ∧ GLConj Z₀ C
  swap
  · refine ⟨∅, by simp, fun C hC => absurd ⟨C, hC⟩ hne⟩
  obtain ⟨C₀, ⟨H₀, hH₀, hss₀, hZ₀', hnon₀, rfl⟩, h₀, hh₀⟩ := hne
  have hZ₀ : ∃ m k : ℕ, m * k = Fintype.card ι ∧
      Nonempty (Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K) := by
    obtain ⟨m, k, -, hmk, ⟨e⟩⟩ := commutant_equiv_matrix hss₀ hZ₀' hnon₀
    obtain ⟨e'⟩ := nonempty_algEquiv_of_conjSet hh₀
    exact ⟨m, k, hmk, ⟨e'.trans e⟩⟩
  obtain ⟨P, hP, hcl⟩ := exists_formClassReps2c hB hnd hZ₀
  let f : P → Subalgebra K (Matrix ι ι K) := fun k =>
    if hk : ∃ C' : Subalgebra K (Matrix ι ι K), (C' : Set (Matrix ι ι K)) = conjSet k.1 Z₀
    then hk.choose else ⊥
  refine ⟨Set.range f, ?_, ?_⟩
  · refine le_trans ?_ hP
    rw [Nat.card_coe_set_eq]
    haveI : Finite P := Finite.of_injective (fun k : P => k.1) Subtype.val_injective
    have := Set.ncard_image_le (f := f) (Set.toFinite (Set.univ : Set P))
    rw [← Set.image_univ]
    refine this.trans ?_
    rw [Set.ncard_univ]
  · rintro C ⟨⟨H, hH, -, -, -, rfl⟩, h, hh⟩
    obtain ⟨k, hk, g, hg, m, hm, hgkm⟩ :=
      hcl h _ hh (commutant_isStarStable hB hnd hH)
    refine ⟨f ⟨k, hk⟩, ⟨_, rfl⟩, g, hg, ?_⟩
    have hex := exists_subalgebra_conjSet k Z₀
    have hfk : (f ⟨k, hk⟩ : Set (Matrix ι ι K)) = conjSet k Z₀ := by
      simp only [f, dif_pos hex]; exact hex.choose_spec
    rw [hfk, hh, hgkm, conjSet_mul, conjSet_mul, ← hm]
    rfl

/-- The quadratic form `v ↦ Q (g v)`. -/
noncomputable def conjQuad (Q : QuadraticForm K (ι → K)) (g : Matrix ι ι K) :
    QuadraticForm K (ι → K) :=
  Q.comp (Matrix.toLin' g)

/-- Evaluation of the conjugated quadratic form: `conjQuad Q g v = Q (g v)`. -/
theorem conjQuad_apply (Q : QuadraticForm K (ι → K)) (g : Matrix ι ι K) (v : ι → K) :
    conjQuad Q g v = Q (g *ᵥ v) := rfl

/-- The polar form of a conjugated quadratic form is the conjugate of the polar form. -/
theorem polar_conjQuad (Q : QuadraticForm K (ι → K)) (g : Matrix ι ι K) (u v : ι → K) :
    QuadraticMap.polarBilin (conjQuad Q g) u v =
      conjForm (QuadraticMap.polarBilin Q) g u v := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, conjQuad_apply,
    conjForm_apply, Matrix.mulVec_add]

/-- A nondegenerate polar bilinear form is nondegenerate in the `NondegOn ⊤` sense. -/
theorem polar_nondegOn {Q : QuadraticForm K (ι → K)}
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    KeyThm.T1.ClassNum.NondegOn (QuadraticMap.polarBilin Q) ⊤ := by
  intro u _ hu
  exact hnd.1 u fun w => hu w trivial

/-- There are finitely many quadratic forms on `ι → K` when `K` is finite. -/
instance instFiniteQuad : Finite (QuadraticForm K (ι → K)) :=
  Finite.of_injective (fun Q : QuadraticForm K (ι → K) => (⇑Q : (ι → K) → K))
    DFunLike.coe_injective

/-- The commutant of a group of isometries of a quadratic form is stable under the adjoint
involution of the polar form. -/
theorem commutant_isStarStable_quad {Q : QuadraticForm K (ι → K)}
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {H : Subgroup (GL ι K)} (hH : H ≤ isomQ Q) :
    IsStarStable (QuadraticMap.polarBilin Q) (commutant H) := by
  intro X hX
  obtain ⟨Y, hY⟩ := exists_adjoint (polar_nondegOn hnd) Function.bijective_id X
  exact ⟨Y, IsAdj.mem_commutant (polar_nondegOn hnd) Function.injective_id
    (hH.trans (isomQ_le_isomGL_polar Q)) hX hY, hY⟩

/-- The conjugate subgroup `h⁻¹ H h`. -/
def conjSubgroup (h : GL ι K) (H : Subgroup (GL ι K)) : Subgroup (GL ι K) :=
  H.comap (MulAut.conj h).toMonoidHom

/-- Membership in a conjugated subgroup: `x ∈ conjSubgroup h H ↔ h x h⁻¹ ∈ H`. -/
theorem mem_conjSubgroup {h x : GL ι K} {H : Subgroup (GL ι K)} :
    x ∈ conjSubgroup h H ↔ h * x * h⁻¹ ∈ H := Iff.rfl

/-- The algebra automorphism `conjAlgEquiv g` is `X ↦ g X g⁻¹`. -/
theorem conjAlgEquiv_apply (g : GL ι K) (X : Matrix ι ι K) :
    conjAlgEquiv g X = (g : Matrix ι ι K) * X * (g⁻¹ : GL ι K) := rfl

/-- If `H` consists of isometries of `Q`, then `conjSubgroup h H` consists of isometries of the conjugated form `conjQuad Q h`. -/
theorem conjSubgroup_le_isomQ {Q : QuadraticForm K (ι → K)} {H : Subgroup (GL ι K)}
    (hH : H ≤ isomQ Q) (h : GL ι K) :
    conjSubgroup h H ≤ isomQ (conjQuad Q (h : Matrix ι ι K)) := by
  intro x hx v
  have h1 : h * x * h⁻¹ ∈ isomQ Q := hH hx
  have h2 : Q (((h * x * h⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ ((h : Matrix ι ι K) *ᵥ v)) =
      Q ((h : Matrix ι ι K) *ᵥ v) := h1 _
  have e : ((h * x * h⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ ((h : Matrix ι ι K) *ᵥ v) =
      (h : Matrix ι ι K) *ᵥ ((x : Matrix ι ι K) *ᵥ v) := by
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, gl_inv_mulVec_mulVec]
  rw [e] at h2
  exact h2

/-- Conjugating a semisimple representation gives a semisimple representation. -/
theorem isSemisimpleRep_conjSubgroup {H : Subgroup (GL ι K)} (hss : IsSemisimpleRep H)
    (h : GL ι K) : IsSemisimpleRep (conjSubgroup h H) := by
  intro W hW
  have hW1 : IsInvSub H (gmap h W) := by
    intro y hy v hv
    obtain ⟨w, hw, rfl⟩ := hv
    have hx : h⁻¹ * y * h ∈ conjSubgroup h H := by
      rw [mem_conjSubgroup]
      have : h * (h⁻¹ * y * h) * h⁻¹ = y := by group
      rw [this]; exact hy
    refine ⟨((h⁻¹ * y * h : GL ι K) : Matrix ι ι K) *ᵥ w, hW _ hx w hw, ?_⟩
    simp only [Matrix.toLin'_apply, Units.val_mul, ← Matrix.mulVec_mulVec,
      gl_mulVec_inv_mulVec]
  obtain ⟨W1', hW1', hc⟩ := hss _ hW1
  let e : (ι → K) ≃ₗ[K] (ι → K) :=
    { Matrix.toLin' (h⁻¹ : GL ι K).1 with
      invFun := fun v => (h : Matrix ι ι K) *ᵥ v
      left_inv := fun v => gl_mulVec_inv_mulVec h v
      right_inv := fun v => gl_inv_mulVec_mulVec h v }
  have hmap : ∀ U : Submodule K (ι → K), gmap h⁻¹ U = U.map e.toLinearMap := fun U => rfl
  refine ⟨gmap h⁻¹ W1', ?_, ?_⟩
  · intro x hx v hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hx' : h * x * h⁻¹ ∈ H := hx
    refine ⟨((h * x * h⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ u, hW1' _ hx' u hu, ?_⟩
    simp only [Matrix.toLin'_apply, Units.val_mul, ← Matrix.mulVec_mulVec,
      gl_inv_mulVec_mulVec]
  · have hc' := Submodule.isCompl_map e hc
    have hW : (gmap h W).map e.toLinearMap = W := by
      ext v
      constructor
      · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
        simpa [e, Matrix.toLin'_apply, gl_inv_mulVec_mulVec] using hw
      · intro hv
        refine ⟨(h : Matrix ι ι K) *ᵥ v, ⟨v, hv, rfl⟩, ?_⟩
        simp [e, Matrix.toLin'_apply, gl_inv_mulVec_mulVec]
    rw [hW] at hc'
    rw [hmap]
    exact hc'

/-- If the commutant of `H` is the conjugate `h Z₀ h⁻¹`, then the commutant of `conjSubgroup h H` is `Z₀`. -/
theorem commutant_conjSubgroup {H : Subgroup (GL ι K)} {Z₀ C : Subalgebra K (Matrix ι ι K)}
    {h : GL ι K} (hc : commutant H = C) (hh : (C : Set (Matrix ι ι K)) = conjSet h Z₀) :
    commutant (conjSubgroup h H) = Z₀ := by
  have hu : ∀ x : GL ι K, conjAlgEquiv h (x : Matrix ι ι K) = ((h * x * h⁻¹ : GL ι K) : Matrix ι ι K) :=
    fun x => by rw [conjAlgEquiv_apply]; simp only [Units.val_mul]
  have key : ∀ X : Matrix ι ι K,
      X ∈ commutant (conjSubgroup h H) ↔ conjAlgEquiv h X ∈ commutant H := by
    intro X
    constructor
    · intro hX y hy
      have hx : h⁻¹ * y * h ∈ conjSubgroup h H := by
        rw [mem_conjSubgroup]
        have : h * (h⁻¹ * y * h) * h⁻¹ = y := by group
        rw [this]; exact hy
      have h1 := congrArg (conjAlgEquiv h) (hX _ hx)
      rw [map_mul, map_mul, hu] at h1
      have : h * (h⁻¹ * y * h) * h⁻¹ = y := by group
      rw [this] at h1
      exact h1
    · intro hX x hx
      have h1 := hX _ hx
      apply (conjAlgEquiv h).injective
      rw [map_mul, map_mul, hu]
      exact h1
  ext X
  rw [key, hc]
  have : conjAlgEquiv h X ∈ (C : Set (Matrix ι ι K)) ↔ X ∈ Z₀ := by
    rw [hh]
    constructor
    · rintro ⟨Y, hY, hYX⟩
      have : Y = X := (conjAlgEquiv h).injective hYX
      rwa [this] at hY
    · intro hX; exact ⟨X, hX, rfl⟩
  exact this

/-- Symmetric (`σ = id`) analogue of `forms_class_bound2c`. -/
theorem forms_class_bound2c_symm {Z₀ : Subalgebra K (Matrix ι ι K)}
    (hZ₀ : ∃ m k : ℕ, m * k = Fintype.card ι ∧ Nonempty (Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K)) :
    ∃ R : Set ((ι → K) →ₗ[K] (ι → K) →ₛₗ[RingHom.id K] K), Nat.card R ≤ 16 ∧
      ∀ B' : (ι → K) →ₗ[K] (ι → K) →ₛₗ[RingHom.id K] K, (∀ u v, B' v u = B' u v) →
        KeyThm.T1.ClassNum.NondegOn B' ⊤ → IsStarStable B' Z₀ →
        ∃ B'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ u v,
          B' u v = B'' ((n : Matrix ι ι K) *ᵥ u) ((n : Matrix ι ι K) *ᵥ v) := by
  obtain ⟨m, k, hmk, ⟨e⟩⟩ := hZ₀
  exact forms_class_bound2c_of_std_symm hmk e

/-- **Quadratic form classes, odd characteristic.**  For `2 ≠ 0` a quadratic form is determined
by its (symmetric) polar form, `Q'(v) = polar(v,v)/2`, so this reduces to
`forms_class_bound2c_symm`. -/
theorem quad_forms_class_bound2c_odd (h2 : (2 : K) ≠ 0)
    {Z₀ : Subalgebra K (Matrix ι ι K)}
    (hZ₀ : ∃ m k : ℕ, m * k = Fintype.card ι ∧ Nonempty (Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K)) :
    ∃ R : Set (QuadraticForm K (ι → K)), Nat.card R ≤ 16 ∧
      ∀ Q' : QuadraticForm K (ι → K), (QuadraticMap.polarBilin Q').Nondegenerate →
        IsStarStable (QuadraticMap.polarBilin Q') Z₀ →
        ∃ Q'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ v,
          Q' v = Q'' ((n : Matrix ι ι K) *ᵥ v) := by
  classical
  obtain ⟨R₀, hR₀, hcl⟩ := forms_class_bound2c_symm hZ₀
  let ψ : ((ι → K) →ₗ[K] (ι → K) →ₛₗ[RingHom.id K] K) → QuadraticForm K (ι → K) :=
    fun B => (2 : K)⁻¹ • LinearMap.BilinMap.toQuadraticMap B
  have hψ : ∀ B v, ψ B v = (2 : K)⁻¹ * B v v := fun B v => by
    simp [ψ, LinearMap.BilinMap.toQuadraticMap_apply]
  refine ⟨ψ '' R₀, ?_, ?_⟩
  · haveI : Finite R₀ := Finite.of_injective (fun x : R₀ => x.1) Subtype.val_injective
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_image_le (Set.toFinite R₀)).trans (by rwa [← Nat.card_coe_set_eq])
  · intro Q' hnd hst
    obtain ⟨B'', hB'', n, hn, hB⟩ := hcl (QuadraticMap.polarBilin Q')
      (fun u v => by simp only [QuadraticMap.polarBilin_apply_apply]; exact QuadraticMap.polar_comm _ _ _)
      (polar_nondegOn hnd) hst
    refine ⟨ψ B'', ⟨B'', hB'', rfl⟩, n, hn, fun v => ?_⟩
    have h1 := hB v v
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self] at h1
    rw [hψ, ← h1, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- A subalgebra of `M_ι(K)` isomorphic to `M_{|ι|}(K)` is everything. -/
theorem eq_top_of_matrix_equiv {Z₀ : Subalgebra K (Matrix ι ι K)}
    (e : Z₀ ≃ₐ[K] Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) K) : Z₀ = ⊤ := by
  apply Algebra.toSubmodule_eq_top.1
  apply Submodule.eq_top_of_finrank_eq
  show Module.finrank K Z₀ = _
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Module.finrank_matrix]
  simp

/-- **Quadratic form classes, characteristic 2.**  For `k = 1` we have `Z₀ = ⊤` and use
`quad_forms_class_bound_top`; for `k ≥ 2` the hypothesis on `H` gives `NoFixedFunctional` and we
transport `std_quad_class_bound_char_two`. -/
theorem quad_forms_class_bound2c_char_two (h2 : (2 : K) = 0)
    {Z₀ : Subalgebra K (Matrix ι ι K)}
    (hZ₀ : ∃ m k : ℕ, m * k = Fintype.card ι ∧ Nonempty (Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K)) :
    ∃ R : Set (QuadraticForm K (ι → K)), Nat.card R ≤ 16 ∧
      ∀ Q' : QuadraticForm K (ι → K), (QuadraticMap.polarBilin Q').Nondegenerate →
        (∃ H : Subgroup (GL ι K), H ≤ isomQ Q' ∧ IsSemisimpleRep H ∧ commutant H = Z₀) →
        ∃ Q'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ v,
          Q' v = Q'' ((n : Matrix ι ι K) *ᵥ v) := by
  classical
  obtain ⟨m, k, hmk, ⟨e⟩⟩ := hZ₀
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨{0}, by simp, fun Q' _ _ => ⟨0, rfl, 1, (normSet _).one_mem, fun v => ?_⟩⟩
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    simp
  have hk0 : k ≠ 0 := by
    rintro rfl
    have := Fintype.card_pos (α := ι)
    omega
  by_cases hk : k = 1
  · subst hk
    have hm : m = Fintype.card ι := by simpa using hmk
    subst hm
    have htop : Z₀ = ⊤ := eq_top_of_matrix_equiv e
    subst htop
    obtain ⟨R, hR, hcl⟩ := quad_forms_class_bound_top (ι := ι) (K := K)
    refine ⟨R, hR.trans (by norm_num), fun Q' hnd _ => ?_⟩
    obtain ⟨Q'', hQ'', n, hn⟩ := hcl Q' hnd
    exact ⟨Q'', hQ'', n, fun X => by simp, hn⟩
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨R, hR, hcl⟩ := quad_forms_class_bound2c_of_std
      (std_quad_class_bound_char_two h2 m k hk2) hmk e
    exact ⟨R, hR.trans (by norm_num), fun Q' hnd ⟨H, hH, hss, hc⟩ =>
      hcl Q' hnd (hc ▸ commutant_isStarStable_quad hnd hH)
        (noFixedFunctional_of_hyp hmk e hk2 hH hss hc)⟩

/-- **Quadratic form classes for the tensor-type algebra `Z₀ ≅ M_m(K)`.**  The quadratic forms `Q'`
with nondegenerate polar form that are invariant under a semisimple group `H` with commutant `Z₀`
fall into at most `16` classes under `N_GL(Z₀)` (acting by `Q' ↦ Q'(n ·)`).  Quadratic analogue of
`forms_class_bound2c`.  (The hypothesis on `H` is needed in characteristic 2, where without it the
classes are unbounded.)  TODO (task). -/
theorem quad_forms_class_bound2c
    {Z₀ : Subalgebra K (Matrix ι ι K)}
    (hZ₀ : ∃ m k : ℕ, m * k = Fintype.card ι ∧ Nonempty (Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K)) :
    ∃ R : Set (QuadraticForm K (ι → K)), Nat.card R ≤ 16 ∧
      ∀ Q' : QuadraticForm K (ι → K), (QuadraticMap.polarBilin Q').Nondegenerate →
        (∃ H : Subgroup (GL ι K), H ≤ isomQ Q' ∧ IsSemisimpleRep H ∧ commutant H = Z₀) →
        ∃ Q'' ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ v,
          Q' v = Q'' ((n : Matrix ι ι K) *ᵥ v) := by
  by_cases h2 : (2 : K) = 0
  · exact quad_forms_class_bound2c_char_two h2 hZ₀
  · obtain ⟨R, hR, hcl⟩ := quad_forms_class_bound2c_odd h2 hZ₀
    exact ⟨R, hR, fun Q' hnd ⟨H, hH, _, hcm⟩ =>
      hcl Q' hnd (hcm ▸ commutant_isStarStable_quad hnd hH)⟩

/-- **Form classes for a fixed `GL`-class of tensor-type algebras, quadratic kind**: reduction to
`quad_forms_class_bound2c`. -/
theorem exists_formClassReps2c_quad (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {Z₀ : Subalgebra K (Matrix ι ι K)}
    (hZ₀ : ∃ m k : ℕ, m * k = Fintype.card ι ∧ Nonempty (Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K)) :
    ∃ P : Set (GL ι K), Nat.card P ≤ 16 ∧
      ∀ (h : GL ι K) (C : Subalgebra K (Matrix ι ι K)),
        (C : Set (Matrix ι ι K)) = conjSet h Z₀ →
        (∃ H : Subgroup (GL ι K), H ≤ isomQ Q ∧ IsSemisimpleRep H ∧ commutant H = C) →
        ∃ k ∈ P, ∃ g ∈ isomQ Q, ∃ m : GL ι K,
          (Z₀ : Set (Matrix ι ι K)) = conjSet m Z₀ ∧ h = g * k * m := by
  classical
  obtain ⟨R, hR, hcl⟩ := quad_forms_class_bound2c (K := K) (ι := ι) hZ₀
  let Adm : GL ι K → Prop := fun h => ∃ C : Subalgebra K (Matrix ι ι K),
    (C : Set (Matrix ι ι K)) = conjSet h Z₀ ∧
      ∃ H : Subgroup (GL ι K), H ≤ isomQ Q ∧ IsSemisimpleRep H ∧ commutant H = C
  have hadm : ∀ h, Adm h → ∃ r ∈ R, ∃ n ∈ normSet (Z₀ : Set (Matrix ι ι K)), ∀ v,
      conjQuad Q (h : Matrix ι ι K) v = r ((n : Matrix ι ι K) *ᵥ v) := by
    rintro h ⟨C, hh, H, hH, hss, hcm⟩
    refine hcl _ ?_ ⟨conjSubgroup h H, conjSubgroup_le_isomQ hH h,
      isSemisimpleRep_conjSubgroup hss h, commutant_conjSubgroup hcm hh⟩
    · have hl : LinearMap.SeparatingLeft (QuadraticMap.polarBilin (conjQuad Q (h : Matrix ι ι K))) := by
        intro u hu
        have := conjForm_nondeg (polar_nondegOn hnd) h
        refine this u trivial fun w _ => ?_
        rw [← polar_conjQuad]; exact hu w
      refine ⟨hl, fun u hu => hl u fun w => ?_⟩
      simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm] using hu w
  choose! r hr n hn hrn using hadm
  let rep : R → GL ι K := fun ρ =>
    if hρ : ∃ h, Adm h ∧ r h = ρ.1 then hρ.choose else 1
  refine ⟨Set.range rep, ?_, ?_⟩
  · haveI : Finite R := Finite.of_injective (fun x : R => x.1) Subtype.val_injective
    exact (Finite.card_range_le rep).trans hR
  · rintro h C hh hC
    have hA : Adm h := ⟨C, hh, hC⟩
    have hρ : ∃ h', Adm h' ∧ r h' = r h := ⟨h, hA, rfl⟩
    let ρ : R := ⟨r h, hr h hA⟩
    have hk : Adm (rep ρ) ∧ r (rep ρ) = r h := by
      have : rep ρ = hρ.choose := dif_pos hρ
      rw [this]; exact hρ.choose_spec
    set k := rep ρ with hkdef
    refine ⟨k, ⟨ρ, rfl⟩, ?_⟩
    set m : GL ι K := (n k)⁻¹ * n h with hmdef
    have hmn : m ∈ normSet (Z₀ : Set (Matrix ι ι K)) :=
      (normSet (Z₀ : Set (Matrix ι ι K))).mul_mem ((normSet _).inv_mem (hn k hk.1)) (hn h hA)
    refine ⟨h * m⁻¹ * k⁻¹, ?_, m, conjSet_eq_of_mem_normSet hmn, by group⟩
    intro v
    have e1 := hrn h hA
    have e2 := hrn k hk.1
    rw [hk.2] at e2
    have key : ∀ x, Q ((h : Matrix ι ι K) *ᵥ x) =
        Q ((k : Matrix ι ι K) *ᵥ ((m : Matrix ι ι K) *ᵥ x)) := by
      intro x
      have a := e1 x
      simp only [conjQuad_apply] at a
      rw [a]
      have b := e2 ((m : Matrix ι ι K) *ᵥ x)
      simp only [conjQuad_apply] at b
      rw [b]
      simp only [hmdef, Units.val_mul, ← Matrix.mulVec_mulVec]
      rw [gl_mulVec_inv_mulVec]
    have := key ((m⁻¹ * k⁻¹ : GL ι K) *ᵥ v)
    simp only [Units.val_mul, ← Matrix.mulVec_mulVec, gl_mulVec_inv_mulVec] at this ⊢
    exact this

/-- **O2c per `GL`-class, quadratic kind.**  As `comm2c_orbits_sesq_fixed`, for `isomQ Q`:
reduction to `exists_formClassReps2c_quad`. -/
theorem comm2c_orbits_quad_fixed (Q : QuadraticForm K (ι → K))
    (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) (Z₀ : Subalgebra K (Matrix ι ι K)) :
    AlgOrbitBound (isomQ Q) {C ∈ comm2c (isomQ Q) | GLConj Z₀ C} 16 := by
  classical
  by_cases hne : ∃ C, C ∈ comm2c (isomQ Q) ∧ GLConj Z₀ C
  swap
  · refine ⟨∅, by simp, fun C hC => absurd ⟨C, hC⟩ hne⟩
  obtain ⟨C₀, ⟨H₀, hH₀, hss₀, hZ₀', hnon₀, rfl⟩, h₀, hh₀⟩ := hne
  have hZ₀ : ∃ m k : ℕ, m * k = Fintype.card ι ∧
      Nonempty (Z₀ ≃ₐ[K] Matrix (Fin m) (Fin m) K) := by
    obtain ⟨m, k, -, hmk, ⟨e⟩⟩ := commutant_equiv_matrix hss₀ hZ₀' hnon₀
    obtain ⟨e'⟩ := nonempty_algEquiv_of_conjSet hh₀
    exact ⟨m, k, hmk, ⟨e'.trans e⟩⟩
  obtain ⟨P, hP, hcl⟩ := exists_formClassReps2c_quad Q hnd hZ₀
  let f : P → Subalgebra K (Matrix ι ι K) := fun k =>
    if hk : ∃ C' : Subalgebra K (Matrix ι ι K), (C' : Set (Matrix ι ι K)) = conjSet k.1 Z₀
    then hk.choose else ⊥
  refine ⟨Set.range f, ?_, ?_⟩
  · refine le_trans ?_ hP
    rw [Nat.card_coe_set_eq]
    haveI : Finite P := Finite.of_injective (fun k : P => k.1) Subtype.val_injective
    have := Set.ncard_image_le (f := f) (Set.toFinite (Set.univ : Set P))
    rw [← Set.image_univ]
    refine this.trans ?_
    rw [Set.ncard_univ]
  · rintro C ⟨⟨H, hH, hss, -, -, rfl⟩, h, hh⟩
    obtain ⟨k, hk, g, hg, m, hm, hgkm⟩ :=
      hcl h _ hh ⟨H, hH, hss, rfl⟩
    refine ⟨f ⟨k, hk⟩, ⟨_, rfl⟩, g, hg, ?_⟩
    have hex := exists_subalgebra_conjSet k Z₀
    have hfk : (f ⟨k, hk⟩ : Set (Matrix ι ι K)) = conjSet k Z₀ := by
      simp only [f, dif_pos hex]; exact hex.choose_spec
    rw [hfk, hh, hgkm, conjSet_mul, conjSet_mul, ← hm]
    rfl

/-- **O2c, sesquilinear kind.** -/
theorem comm2c_orbits_sesq {σ : K →+* K} {B : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K}
    (hB : IsAltOrHerm σ B) (hnd : KeyThm.T1.ClassNum.NondegOn B ⊤) :
    AlgOrbitBound (isomGL B) (comm2c (isomGL B)) (16 * (Fintype.card ι + 1)) := by
  obtain ⟨R₀, hR₀, hcov⟩ := exists_glClassReps2c (ι := ι) (K := K)
  rw [mul_comm]
  refine algOrbitBound_of_cover hR₀ ?_ fun Z₀ _ => comm2c_orbits_sesq_fixed hB hnd Z₀
  rintro C ⟨H, -, hss, hZ, hnc, hC⟩
  exact hcov C ⟨H, hss, hZ, hnc, hC⟩

/-- **O2c, quadratic kind.** -/
theorem comm2c_orbits_quad (Q : QuadraticForm K (ι → K)) (hnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    AlgOrbitBound (isomQ Q) (comm2c (isomQ Q)) (16 * (Fintype.card ι + 1)) := by
  obtain ⟨R₀, hR₀, hcov⟩ := exists_glClassReps2c (ι := ι) (K := K)
  rw [mul_comm]
  refine algOrbitBound_of_cover hR₀ ?_ fun Z₀ _ => comm2c_orbits_quad_fixed Q hnd Z₀
  rintro C ⟨H, -, hss, hZ, hnc, hC⟩
  exact hcov C ⟨H, hss, hZ, hnc, hC⟩

end NikolovSegal.MS.Forms
