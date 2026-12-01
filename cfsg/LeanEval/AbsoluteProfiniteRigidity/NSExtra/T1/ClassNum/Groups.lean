module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Count
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.OmegaIndex
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.ClassNumberExt
public import CFSG.Open.StatedDefs

/-!
# Class numbers of the matrix groups `StatedSL`, `StatedSp`, `StatedSU`, `StatedOmega`

Matrix groups of the corpus (`CFSG.Open.StatedDefs`) are identified with isometry groups of forms
(`ClassNum/Basic.lean`), and `Nat.card (ConjClasses G) ≤ (p^f)^(16 (n+1))` is derived for every
`StatedClassicalModel G t n p f` (`card_conjClasses_statedClassical_le`).

Blueprint node: step G (groups) of `BLUEPRINT-ClassNumber.md`, i.e. the nodes `KP`/`KC` of
`BLUEPRINT.md` feeding `lieClassNumberPoly` (`Outer/ClassNumberPoly.lean`).  Main results:
`card_conjClasses_statedSL_le`, `card_conjClasses_statedSp_le`, `card_conjClasses_statedSU_le`,
`card_conjClasses_statedOmega{Plus,Odd,Minus}_le`, `card_conjClasses_stated_quotient_le` and the
assembled `card_conjClasses_statedClassical_le`.

Reference: bounds of the shape `k(G) ≤ q^{O(rank)}` of Liebeck–Shalev / Fulman–Guralnick (sharp form
`k(G(q)) ≤ 27.2 q^r`, J. Algebra 2012) are not needed: the crude bound here suffices for the
input to Nikolov–Segal, Ann. of Math. 165 (2007), arXiv:1102.3037; see
`BLUEPRINT-LSClassNumber.md` for why the sharp bound is not formalized.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

open CFSG.Open Matrix

section Transport

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- `GL ι K` as the group of linear automorphisms of `ι → K`. -/
noncomputable def glEquiv : GL ι K ≃* ((ι → K) ≃ₗ[K] (ι → K)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K))

/-- `glEquiv A` acts on `ι → K` as the matrix `A` by `mulVec`. -/
theorem glEquiv_apply (A : GL ι K) (v : ι → K) : glEquiv A v = (A : Matrix ι ι K) *ᵥ v := by
  simp [glEquiv, Matrix.GeneralLinearGroup.toLin, Matrix.toLinAlgEquiv'_apply]

/-- A subgroup of `GL ι K` and a subgroup of `(ι → K) ≃ₗ (ι → K)` that correspond under
`glEquiv` have the same number of conjugacy classes. -/
theorem card_conjClasses_eq_of_iff {H : Subgroup (GL ι K)}
    {S : Subgroup ((ι → K) ≃ₗ[K] (ι → K))} (h : ∀ A : GL ι K, A ∈ H ↔ glEquiv A ∈ S) :
    Nat.card (ConjClasses H) = Nat.card (ConjClasses S) := by
  have hmap : H.map (glEquiv (ι := ι) (K := K)).toMonoidHom = S := by
    ext x
    obtain ⟨A, rfl⟩ := (glEquiv (ι := ι) (K := K)).surjective x
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨B, hB, hBA⟩
      have : B = A := glEquiv.injective hBA
      subst this
      exact (h B).1 hB
    · intro hA
      exact ⟨A, (h A).2 hA, rfl⟩
  exact card_conjClasses_congr
    ((glEquiv (ι := ι) (K := K)).subgroupMap H |>.trans (MulEquiv.subgroupCongr hmap))

/-- The closure of a set that is (the carrier of) a subgroup is that subgroup. -/
theorem closure_eq_of_carrier {G : Type*} [Group G] (S : Set G) (T : Subgroup G)
    (h : ∀ x, x ∈ T ↔ x ∈ S) : Subgroup.closure S = T := by
  have : (T : Set G) = S := Set.ext h
  rw [← this]
  exact T.closure_eq

/-- Cutting a subgroup of `GL` by `det = 1` costs at most `|Kˣ|` classes per class. -/
theorem card_conjClasses_det_ker_le [Finite K] (T H : Subgroup (GL ι K))
    (hH : ∀ A, A ∈ H ↔ A ∈ T ∧ (A : Matrix ι ι K).det = 1) :
    Nat.card (ConjClasses H) ≤ Nat.card Kˣ * Nat.card (ConjClasses T) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have hle : H ≤ T := fun A hA => ((hH A).1 hA).1
  have h1 := card_conjClasses_subgroup_le (H.subgroupOf T)
  have h2 : (H.subgroupOf T).index ≤ Nat.card Kˣ := by
    let f : T →* Kˣ := (Matrix.GeneralLinearGroup.det : GL ι K →* Kˣ).comp T.subtype
    have hker : f.ker = H.subgroupOf T := by
      ext ⟨A, hA⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      rw [hH]
      simp only [f, MonoidHom.comp_apply, Subgroup.subtype_apply, hA, true_and]
      rw [← Units.val_inj, Matrix.GeneralLinearGroup.val_det_apply]
      simp
    rw [← hker, Subgroup.index_ker]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [card_conjClasses_congr (Subgroup.subgroupOfEquivOfLe hle)] at h1
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-- `k(SL_n) ≤ |K^×| · k(GL_n)`. -/
theorem card_conjClasses_det_ker_le_GL [Fintype K] {n : ℕ} (H : Subgroup (GL (Fin n) K))
    (hH : ∀ A, A ∈ H ↔ (A : Matrix (Fin n) (Fin n) K).det = 1) :
    Nat.card (ConjClasses H) ≤ Nat.card Kˣ * (2 * Fintype.card K) ^ n := by
  refine (card_conjClasses_det_ker_le ⊤ H fun A => by simp [hH]).trans ?_
  rw [card_conjClasses_congr (Subgroup.topEquiv (G := GL (Fin n) K))]
  exact Nat.mul_le_mul_left _ (card_conjClasses_GL_le K n)

end Transport

section Forms

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The sesquilinear form `(u, v) ↦ u ⬝ᵥ J *ᵥ σ(v)`. -/
def matForm (J : Matrix ι ι K) (σ : K →+* K) : (ι → K) →ₗ[K] (ι → K) →ₛₗ[σ] K :=
  LinearMap.mk₂'ₛₗ (RingHom.id K) σ (fun (u v : ι → K) => u ⬝ᵥ J *ᵥ (fun i => σ (v i)))
    (fun u u' v => add_dotProduct _ _ _)
    (fun c u v => by simp [smul_dotProduct])
    (fun u v v' => by
      have : (fun i => σ ((v + v') i)) = (fun i => σ (v i)) + (fun i => σ (v' i)) := by
        funext i; simp
      simp only [this, Matrix.mulVec_add, dotProduct_add])
    (fun c u v => by
      have : (fun i => σ ((c • v) i)) = σ c • (fun i => σ (v i)) := by
        funext i; simp
      simp only [this, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul])

/-- Evaluation of `matForm J σ`: `u ⬝ᵥ J *ᵥ σ(v)`. -/
theorem matForm_apply (J : Matrix ι ι K) (σ : K →+* K) (u v : ι → K) :
    matForm J σ u v = u ⬝ᵥ J *ᵥ (fun i => σ (v i)) := rfl

/-- Transport of `matForm J σ` along `A ∈ GL`: its Gram matrix becomes `Aᵀ J σ(A)`. -/
theorem matForm_glEquiv (J : Matrix ι ι K) (σ : K →+* K) (A : GL ι K) (u v : ι → K) :
    matForm J σ (glEquiv A u) (glEquiv A v) =
      u ⬝ᵥ ((A : Matrix ι ι K)ᵀ * J * (A : Matrix ι ι K).map σ) *ᵥ (fun i => σ (v i)) := by
  rw [matForm_apply, glEquiv_apply, glEquiv_apply]
  have : (fun i => σ (((A : Matrix ι ι K) *ᵥ v) i)) =
      (A : Matrix ι ι K).map σ *ᵥ (fun i => σ (v i)) := by
    funext i
    exact RingHom.map_mulVec σ _ _ i
  rw [this, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- An isometry of `matForm J σ` is a matrix `A` with `Aᵀ J σ(A) = J`. -/
theorem isIsometry_matForm_iff (J : Matrix ι ι K) (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x)
    (A : GL ι K) :
    IsIsometry (matForm J σ) (glEquiv A) ↔
      (A : Matrix ι ι K)ᵀ * J * (A : Matrix ι ι K).map σ = J := by
  unfold IsIsometry
  simp only [matForm_glEquiv]
  constructor
  · intro h
    ext i j
    have := h (Pi.single i 1) (fun k => σ ((Pi.single j (1 : K) : ι → K) k))
    have e : (fun k => σ (σ ((Pi.single j (1 : K) : ι → K) k))) = Pi.single j 1 := by
      funext k; rw [hσ]
    rw [e, matForm_apply] at this
    simpa [Matrix.mulVec_single_one, dotProduct_single_one, hσ] using this
  · intro h u v
    rw [h]; rfl

/-- `matForm J σ` is nondegenerate when `J` is invertible and `σ` is an involution. -/
theorem nondegOn_matForm (J J' : Matrix ι ι K) (hJ : J * J' = 1) (σ : K →+* K)
    (hσ : ∀ x, σ (σ x) = x) : NondegOn (matForm J σ) ⊤ := by
  intro u _ hu
  have h1 : u ᵥ* J = 0 := by
    funext j
    have := hu (fun k => σ ((Pi.single j (1 : K) : ι → K) k)) Submodule.mem_top
    rw [matForm_apply] at this
    simp [hσ, Matrix.mulVec_single_one, Matrix.dotProduct_mulVec,
      dotProduct_single_one] at this
    exact this
  calc u = u ᵥ* (J * J') := by rw [hJ]; simp
    _ = 0 := by rw [← Matrix.vecMul_vecMul, h1]; simp

/-- For `σ = id` and `Jᵀ = ε J` with `ε² = 1` (symmetric or alternating-type `J`), `matForm J id`
is `ε`-hermitian. -/
theorem isEpsHermitian_matForm_id (J : Matrix ι ι K) (ε : K) (hJ : Jᵀ = ε • J) (hε : ε * ε = 1) :
    IsEpsHermitian (RingHom.id K) ε (matForm J (RingHom.id K)) where
  invol _ := rfl
  symm u v := by
    simp only [matForm_apply, RingHom.id_apply]
    have h1 : u ⬝ᵥ J *ᵥ v = v ⬝ᵥ Jᵀ *ᵥ u := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    rw [h1, hJ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, hε, one_mul]

/-- For an involution `σ`, the standard form `matForm 1 σ` is `1`-hermitian. -/
theorem isEpsHermitian_matForm_one (σ : K →+* K) (hσ : ∀ x, σ (σ x) = x) :
    IsEpsHermitian σ 1 (matForm (1 : Matrix ι ι K) σ) where
  invol := hσ
  symm u v := by
    simp only [matForm_apply, Matrix.one_mulVec, one_mul, dotProduct, map_sum, map_mul, hσ]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Forms

section Linear

variable (n : ℕ) (K : Type) [Field K] [Finite K]

/-- `StatedSL n K` is the subgroup of `GL (Fin n) K` of determinant-one matrices. -/
theorem statedSL_mem (A : GL (Fin n) K) :
    A ∈ StatedSL n K ↔ (A : Matrix (Fin n) (Fin n) K).det = 1 := by
  have : StatedSL n K = (Matrix.GeneralLinearGroup.det : GL (Fin n) K →* Kˣ).ker := by
    unfold StatedSL
    refine closure_eq_of_carrier _ _ fun A => ?_
    simp only [MonoidHom.mem_ker, Set.mem_setOf_eq]
    rw [← Units.val_inj, Matrix.GeneralLinearGroup.val_det_apply]
    simp
  rw [this]
  simp only [MonoidHom.mem_ker]
  rw [← Units.val_inj, Matrix.GeneralLinearGroup.val_det_apply]
  simp

/-- `k(SL_n(K)) ≤ |K| (2|K|)^n` (as the corpus subgroup `StatedSL`). -/
theorem card_conjClasses_statedSL_le :
    Nat.card (ConjClasses (StatedSL n K)) ≤ Nat.card K * (2 * Nat.card K) ^ n := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  refine (card_conjClasses_det_ker_le_GL _ (statedSL_mem n K)).trans ?_
  rw [Nat.card_eq_fintype_card (α := K)]
  refine Nat.mul_le_mul ?_ le_rfl
  rw [Nat.card_eq_fintype_card, Fintype.card_units]
  omega

end Linear

section Sp

variable (n : ℕ) (K : Type) [Field K] [Finite K]

/-- `k(Sp_{2n}(K)) ≤ (4 |K|³)^{2n}` for the corpus group `StatedSp n K`, as the isometry group of the
standard alternating form (node G of `BLUEPRINT-ClassNumber.md`). -/
theorem card_conjClasses_statedSp_le :
    Nat.card (ConjClasses (StatedSp n K)) ≤ (4 * Nat.card K ^ 3) ^ (2 * n) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  set J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.fromBlocks 0 1 (-1) 0 with hJdef
  have hJJ : J * (-J) = 1 := by
    rw [mul_neg, hJdef]
    simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  have hJt : Jᵀ = (-1 : K) • J := by
    rw [hJdef]
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_smul, Matrix.fromBlocks_neg]
  have hB := isEpsHermitian_matForm_id J (-1) hJt (by simp)
  have hnd := nondegOn_matForm J (-J) hJJ (RingHom.id K) (fun _ => rfl)
  have hH : StatedSp n K =
      (isometryGroup (matForm J (RingHom.id K))).comap (glEquiv (ι := Fin n ⊕ Fin n) (K := K)).toMonoidHom := by
    unfold StatedSp
    refine closure_eq_of_carrier _ _ fun A => ?_
    change IsIsometry _ (glEquiv A) ↔ _
    rw [isIsometry_matForm_iff J (RingHom.id K) (fun _ => rfl)]
    simp
    exact Iff.rfl
  rw [card_conjClasses_eq_of_iff (S := isometryGroup (matForm J (RingHom.id K)))
    (fun A => by rw [hH]; rfl)]
  refine (card_conjClasses_isometryGroup_le hB hnd).trans ?_
  rw [Module.finrank_fintype_fun_eq_card]
  simp [Nat.card_eq_fintype_card, two_mul]

end Sp

section SU

/-- A finite field of cardinality `(p^f)^2` has characteristic `p` (`p` prime). -/
theorem charP_of_card {K : Type*} [Field K] [Fintype K] {p f : ℕ} (hp : p.Prime)
    (hK : Fintype.card K = (p ^ f) ^ 2) : CharP K p := by
  obtain ⟨p', hp'⟩ := CharP.exists K
  obtain ⟨m, hp'prime, hm⟩ := FiniteField.card K p'
  have this : p' ∣ p := by
    have h1 : p' ∣ (p ^ f) ^ 2 := by
      rw [← hK, hm]
      exact dvd_pow_self p' m.ne_zero
    exact hp'prime.dvd_of_dvd_pow (hp'prime.dvd_of_dvd_pow h1)
  have hpp : p' = p := (Nat.prime_dvd_prime_iff_eq hp'prime hp).1 this
  subst hpp
  exact hp'

/-- The involution `x ↦ x^q` of a field with `q^2` elements, `q = p^f`. -/
noncomputable def frobInvol (K : Type*) [Field K] (p f : ℕ) [CharP K p] [Fact p.Prime] : K →+* K :=
  iterateFrobenius K p f

/-- `frobInvol K p f x = x ^ (p ^ f)`. -/
theorem frobInvol_apply (K : Type*) [Field K] (p f : ℕ) [CharP K p] [Fact p.Prime] (x : K) :
    frobInvol K p f x = x ^ (p ^ f) := iterateFrobenius_def p f x

/-- If `|K| = (p^f)²` then `frobInvol K p f` is an involution. -/
theorem frobInvol_invol {K : Type*} [Field K] [Fintype K] (p f : ℕ) [CharP K p] [Fact p.Prime]
    (hK : Fintype.card K = (p ^ f) ^ 2) (x : K) :
    frobInvol K p f (frobInvol K p f x) = x := by
  rw [frobInvol_apply, frobInvol_apply, ← pow_mul, ← sq, ← hK, FiniteField.pow_card]

/-- For an involution `σ`, `Bᵀ σ(B) = 1` implies `σ(B)ᵀ B = 1`. -/
theorem map_transpose_mul_aux {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (σ : K →+* K)
    (hσ : ∀ x, σ (σ x) = x) (B : Matrix ι ι K) (h : Bᵀ * B.map σ = 1) :
    (B.map σ)ᵀ * B = 1 := by
  have := congrArg (fun M : Matrix ι ι K => M.map σ) h
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_map] at this
  have e : B.map (σ ∘ σ) = B := by ext i j; simp [hσ]
  simpa [Matrix.map_map, e] using this

/-- `k(SU_n(q)) ≤ q² (4 q⁶)^n` for the corpus group `StatedSU n q K` with `|K| = q²`, `q = p^f`: the
unitary group has `≤ (4 q⁶)^n` classes and `SU` has index `≤ q+1` (Gallagher). -/
theorem card_conjClasses_statedSU_le (n p f : ℕ) (hp : p.Prime) (K : Type) [Field K] [Finite K]
    (hK : Nat.card K = (p ^ f) ^ 2) :
    Nat.card (ConjClasses (StatedSU n (p ^ f) K)) ≤ (p ^ f) ^ 2 * (4 * (p ^ f) ^ 6) ^ n := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hK
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := charP_of_card hp hK
  set σ : K →+* K := frobInvol K p f with hσdef
  have hσ : ∀ x, σ (σ x) = x := frobInvol_invol p f hK
  have hB := isEpsHermitian_matForm_one (ι := Fin n) σ hσ
  have hnd := nondegOn_matForm (1 : Matrix (Fin n) (Fin n) K) 1 (one_mul _) σ hσ
  set T : Subgroup (GL (Fin n) K) :=
    (isometryGroup (matForm (1 : Matrix (Fin n) (Fin n) K) σ)).comap
      (glEquiv (ι := Fin n) (K := K)).toMonoidHom with hT
  have hTmem : ∀ A : GL (Fin n) K, A ∈ T ↔
      ((A : Matrix (Fin n) (Fin n) K).map (· ^ (p ^ f)))ᵀ * (A : Matrix (Fin n) (Fin n) K) = 1 := by
    intro A
    change IsIsometry _ (glEquiv A) ↔ _
    rw [isIsometry_matForm_iff _ σ hσ, Matrix.mul_one]
    have e : ∀ B : Matrix (Fin n) (Fin n) K, B.map (· ^ (p ^ f)) = B.map σ := by
      intro B; ext i j; simp [frobInvol_apply, hσdef]
    rw [e]
    constructor
    · exact map_transpose_mul_aux σ hσ _
    · intro h
      have e : ((A : Matrix (Fin n) (Fin n) K).map σ).map σ = (A : Matrix (Fin n) (Fin n) K) := by
        ext i j; simp [hσ]
      have h' : ((A : Matrix (Fin n) (Fin n) K).map σ)ᵀ *
          ((A : Matrix (Fin n) (Fin n) K).map σ).map σ = 1 := by rw [e]; exact h
      have := map_transpose_mul_aux σ hσ _ h'
      rwa [e] at this
  let H : Subgroup (GL (Fin n) K) := T ⊓ (Matrix.GeneralLinearGroup.det : GL (Fin n) K →* Kˣ).ker
  have hH : StatedSU n (p ^ f) K = H := by
    unfold StatedSU
    refine closure_eq_of_carrier _ _ fun A => ?_
    simp only [H, Subgroup.mem_inf, MonoidHom.mem_ker, Set.mem_setOf_eq, hTmem]
    rw [← Units.val_inj, Matrix.GeneralLinearGroup.val_det_apply]
    simp [and_comm]
  rw [hH]
  refine (card_conjClasses_det_ker_le T H fun A => ?_).trans ?_
  · simp only [H, Subgroup.mem_inf, MonoidHom.mem_ker]
    rw [← Units.val_inj, Matrix.GeneralLinearGroup.val_det_apply]
    simp
  rw [card_conjClasses_eq_of_iff (S := isometryGroup (matForm (1 : Matrix (Fin n) (Fin n) K) σ))
    (fun A => Iff.rfl)]
  have h1 := card_conjClasses_isometryGroup_le hB hnd
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hK] at h1
  have h2 : Nat.card Kˣ ≤ (p ^ f) ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hK]; omega
  refine Nat.mul_le_mul h2 (h1.trans ?_)
  rw [← pow_mul]

end SU

section Orth

variable (n : ℕ) (K : Type) [Field K]

/-- The hyperbolic quadratic form `∑ x_i y_i` as a `QuadraticForm`. -/
noncomputable def plusForm : QuadraticForm K (Fin n ⊕ Fin n → K) :=
  ∑ i : Fin n, QuadraticMap.linMulLin (LinearMap.proj (Sum.inl i) : (Fin n ⊕ Fin n → K) →ₗ[K] K)
    (LinearMap.proj (Sum.inr i))

/-- `plusForm` agrees with the corpus form `StatedQuadPlus`. -/
theorem plusForm_apply (v : Fin n ⊕ Fin n → K) : plusForm n K v = StatedQuadPlus n K v := by
  simp [plusForm, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore, QuadraticMap.sum_apply]

/-- The polar form of `plusForm` is nondegenerate (in every characteristic). -/
theorem nondegOn_plusForm : NondegOn (QuadraticMap.polarBilin (plusForm n K)) ⊤ := by
  intro x _ hx
  have key : ∀ y, QuadraticMap.polar (plusForm n K) x y = 0 := fun y => by
    simpa using hx y Submodule.mem_top
  funext k
  rcases k with j | j
  · have := key (Pi.single (Sum.inr j) 1)
    simp [QuadraticMap.polar, plusForm_apply, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore,
      Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add] at this
    simpa using this
  · have := key (Pi.single (Sum.inl j) 1)
    simp [QuadraticMap.polar, plusForm_apply, StatedQuadPlus, CFSG.MatrixModel.plusQuadCore,
      Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add] at this
    simpa using this

/-- The quadratic form `∑ x_i y_i + z²` of odd dimension. -/
noncomputable def oddForm : QuadraticForm K (Fin n ⊕ Fin n ⊕ Unit → K) :=
  (∑ i : Fin n, QuadraticMap.linMulLin
    (LinearMap.proj (Sum.inl i) : (Fin n ⊕ Fin n ⊕ Unit → K) →ₗ[K] K)
    (LinearMap.proj (Sum.inr (Sum.inl i)))) +
  QuadraticMap.linMulLin (LinearMap.proj (Sum.inr (Sum.inr ())) : (Fin n ⊕ Fin n ⊕ Unit → K) →ₗ[K] K)
    (LinearMap.proj (Sum.inr (Sum.inr ())))

/-- `oddForm` agrees with the corpus form `StatedQuadOdd`. -/
theorem oddForm_apply (v : Fin n ⊕ Fin n ⊕ Unit → K) : oddForm n K v = StatedQuadOdd n K v := by
  simp [oddForm, StatedQuadOdd, QuadraticMap.sum_apply, pow_two]

/-- In odd characteristic the polar form of `oddForm` is nondegenerate. -/
theorem nondegOn_oddForm (h2 : (2 : K) ≠ 0) :
    NondegOn (QuadraticMap.polarBilin (oddForm n K)) ⊤ := by
  intro x _ hx
  have key : ∀ y, QuadraticMap.polar (oddForm n K) x y = 0 := fun y => by
    simpa using hx y Submodule.mem_top
  funext k
  rcases k with j | j | j
  · have := key (Pi.single (Sum.inr (Sum.inl j)) 1)
    simp [QuadraticMap.polar, oddForm_apply, StatedQuadOdd,
      Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add] at this
    simpa using this
  · have := key (Pi.single (Sum.inl j) 1)
    simp [QuadraticMap.polar, oddForm_apply, StatedQuadOdd,
      Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add] at this
    simpa using this
  · have := key (Pi.single (Sum.inr (Sum.inr ())) 1)
    simp [QuadraticMap.polar, oddForm_apply, StatedQuadOdd,
      Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add] at this
    have h3 : 2 * x (Sum.inr (Sum.inr ())) = 0 := by linear_combination this
    have h4 := (mul_eq_zero.1 h3).resolve_left h2
    cases j
    simpa using h4

/-- If `s² + b s + c` has no root in a finite field, then `b² - 4c ≠ 0`. -/
theorem disc_ne_zero [Finite K] {b c : K} (h : ∀ s : K, s ^ 2 + b * s + c ≠ 0) : b ^ 2 - 4 * c ≠ 0 := by
  intro hd
  by_cases h2 : (2 : K) = 0
  · have hb : b = 0 := by
      have : b ^ 2 = 0 := by
        have h4 : (4 : K) = 0 := by
          have : (4 : K) = 2 * 2 := by norm_num
          rw [this, h2, zero_mul]
        rw [h4, zero_mul, sub_zero] at hd
        exact hd
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h2)
    obtain ⟨r, hr⟩ := isSquare_of_charTwo' c
    refine h r ?_
    rw [hb, zero_mul, add_zero, hr]
    linear_combination r ^ 2 * h2
  · refine h (-b / 2) ?_
    field_simp
    linear_combination (-1 : K) * hd

/-- The quadratic form `∑ x_i y_i + z₀² + b z₀ z₁ + c z₁²` of minus type. -/
noncomputable def minusForm (m : ℕ) (b c : K) : QuadraticForm K (Fin m ⊕ Fin m ⊕ Fin 2 → K) :=
  (∑ i : Fin m, QuadraticMap.linMulLin
    (LinearMap.proj (Sum.inl i) : (Fin m ⊕ Fin m ⊕ Fin 2 → K) →ₗ[K] K)
    (LinearMap.proj (Sum.inr (Sum.inl i)))) +
  QuadraticMap.linMulLin
    (LinearMap.proj (Sum.inr (Sum.inr 0)) : (Fin m ⊕ Fin m ⊕ Fin 2 → K) →ₗ[K] K)
    (LinearMap.proj (Sum.inr (Sum.inr 0))) +
  b • QuadraticMap.linMulLin
    (LinearMap.proj (Sum.inr (Sum.inr 0)) : (Fin m ⊕ Fin m ⊕ Fin 2 → K) →ₗ[K] K)
    (LinearMap.proj (Sum.inr (Sum.inr 1))) +
  c • QuadraticMap.linMulLin
    (LinearMap.proj (Sum.inr (Sum.inr 1)) : (Fin m ⊕ Fin m ⊕ Fin 2 → K) →ₗ[K] K)
    (LinearMap.proj (Sum.inr (Sum.inr 1)))

/-- `minusForm K (n - 1) b c` agrees with the corpus form `StatedQuadMinus n K b c`. -/
theorem minusForm_apply (b c : K) (v : Fin (n - 1) ⊕ Fin (n - 1) ⊕ Fin 2 → K) :
    minusForm K (n - 1) b c v = StatedQuadMinus n K b c v := by
  simp [minusForm, StatedQuadMinus, CFSG.MatrixModel.minusQuadCore, QuadraticMap.sum_apply,
    pow_two, mul_assoc]

/-- When `s² + b s + c` is irreducible, the polar form of `minusForm` is nondegenerate. -/
theorem nondegOn_minusForm [Finite K] (m : ℕ) (b c : K) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    NondegOn (QuadraticMap.polarBilin (minusForm K m b c)) ⊤ := by
  have hd := disc_ne_zero K hirr
  intro x _ hx
  have key : ∀ y, QuadraticMap.polar (minusForm K m b c) x y = 0 := fun y => by
    simpa using hx y Submodule.mem_top
  have e : ∀ v, minusForm K m b c v = ∑ i : Fin m, v (Sum.inl i) * v (Sum.inr (Sum.inl i)) +
      v (Sum.inr (Sum.inr 0)) * v (Sum.inr (Sum.inr 0)) +
      b * (v (Sum.inr (Sum.inr 0)) * v (Sum.inr (Sum.inr 1))) +
      c * (v (Sum.inr (Sum.inr 1)) * v (Sum.inr (Sum.inr 1))) := by
    intro v
    simp [minusForm, QuadraticMap.sum_apply]
  have k0 := key (Pi.single (Sum.inr (Sum.inr 0)) 1)
  have k1 := key (Pi.single (Sum.inr (Sum.inr 1)) 1)
  simp [QuadraticMap.polar, e, Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add] at k0 k1
  funext k
  rcases k with j | j | j
  · have := key (Pi.single (Sum.inr (Sum.inl j)) 1)
    simp [QuadraticMap.polar, e, Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add] at this
    simpa using this
  · have := key (Pi.single (Sum.inl j) 1)
    simp [QuadraticMap.polar, e, Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add] at this
    simpa using this
  · have h0 : 2 * x (Sum.inr (Sum.inr 0)) + b * x (Sum.inr (Sum.inr 1)) = 0 := by
      linear_combination k0
    have h1 : b * x (Sum.inr (Sum.inr 0)) + 2 * c * x (Sum.inr (Sum.inr 1)) = 0 := by
      linear_combination k1
    fin_cases j
    · have : (b ^ 2 - 4 * c) * x (Sum.inr (Sum.inr 0)) = 0 := by
        linear_combination (-(2 * c)) * h0 + b * h1
      simpa [hd] using this
    · have : (b ^ 2 - 4 * c) * x (Sum.inr (Sum.inr 1)) = 0 := by
        linear_combination b * h0 + (-2) * h1
      simpa [hd] using this

end Orth

section Omega

/-- Class number of `StatedOmega Q` from the class number of `O(Q)` and the index of `Ω` in the
matrix orthogonal group. -/
theorem card_conjClasses_omega_le {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    [Finite K] (Qf : QuadraticForm K (ι → K)) (hnd : NondegOn (QuadraticMap.polarBilin Qf) ⊤)
    (hrel : (StatedOmega (⇑Qf)).relIndex (CFSG.MatrixModel.isometryCore (⇑Qf)) ≤ 4) :
    Nat.card (ConjClasses (StatedOmega (⇑Qf))) ≤
      4 * (4 * Nat.card K ^ 4) ^ Fintype.card ι := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  set O := CFSG.MatrixModel.isometryCore (⇑Qf) with hOdef
  have hO : O = (quadIsometryGroup Qf).comap (glEquiv (ι := ι) (K := K)).toMonoidHom := by
    rw [hOdef]
    unfold CFSG.MatrixModel.isometryCore
    refine closure_eq_of_carrier _ _ fun A => ?_
    change (∀ v, Qf (glEquiv A v) = Qf v) ↔ _
    simp [glEquiv_apply]
  have hle : StatedOmega (⇑Qf) ≤ O := by
    unfold StatedOmega
    refine Subgroup.commutator_le.2 fun a ha b hb => ?_
    exact O.mul_mem (O.mul_mem ha hb) (O.inv_mem (O.mul_mem hb ha)) |> fun h => by
      simpa [commutatorElement_def, mul_assoc] using
        O.mul_mem (O.mul_mem (O.mul_mem ha hb) (O.inv_mem ha)) (O.inv_mem hb)
  have h1 := card_conjClasses_subgroup_le ((StatedOmega (⇑Qf)).subgroupOf O)
  rw [card_conjClasses_congr (Subgroup.subgroupOfEquivOfLe hle)] at h1
  have h2 : Nat.card (ConjClasses O) =
      Nat.card (ConjClasses (quadIsometryGroup Qf)) :=
    card_conjClasses_eq_of_iff (fun A => by rw [hO]; rfl)
  rw [h2] at h1
  have h3 := card_conjClasses_quadIsometryGroup_le Qf hnd
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h3
  exact h1.trans (Nat.mul_le_mul hrel h3)

end Omega

section OmegaFamilies

open CFSG.MatrixModel

variable (n : ℕ) (K : Type) [Field K] [Finite K]

/-- `k(Ω⁺_{2n}(K)) ≤ 4 (4 |K|⁴)^{2n}` for `n ≥ 4`. -/
theorem card_conjClasses_statedOmegaPlus_le (hn : 4 ≤ n) :
    Nat.card (ConjClasses (StatedOmega (StatedQuadPlus n K))) ≤
      4 * (4 * Nat.card K ^ 4) ^ (n + n) := by
  have e : StatedQuadPlus n K = ⇑(plusForm n K) := funext fun v => (plusForm_apply n K v).symm
  have := card_conjClasses_omega_le (plusForm n K) (nondegOn_plusForm n K)
    (by rw [← e]; exact statedOmega_relIndex_le_quadPlus K hn)
  rw [← e] at this
  simpa using this

/-- `k(Ω_{2n+1}(K)) ≤ 4 (4 |K|⁴)^{2n+1}` for `n ≥ 3` in odd characteristic. -/
theorem card_conjClasses_statedOmegaOdd_le (hn : 3 ≤ n) (h2 : (2 : K) ≠ 0) :
    Nat.card (ConjClasses (StatedOmega (StatedQuadOdd n K))) ≤
      4 * (4 * Nat.card K ^ 4) ^ (n + (n + 1)) := by
  have e : StatedQuadOdd n K = ⇑(oddForm n K) := funext fun v => (oddForm_apply n K v).symm
  have := card_conjClasses_omega_le (oddForm n K) (nondegOn_oddForm n K h2)
    (by rw [← e]; exact statedOmega_relIndex_le_quadOdd K hn h2)
  rw [← e] at this
  simpa using this

/-- `k(Ω⁻_{2n}(K)) ≤ 4 (4 |K|⁴)^{2n}` for `n ≥ 4`, where the form is defined by an irreducible
quadratic `s² + b s + c`. -/
theorem card_conjClasses_statedOmegaMinus_le (hn : 4 ≤ n) (b c : K) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    Nat.card (ConjClasses (StatedOmega (StatedQuadMinus n K b c))) ≤
      4 * (4 * Nat.card K ^ 4) ^ (n - 1 + (n - 1 + 2)) := by
  have e : StatedQuadMinus n K b c = ⇑(minusForm K (n - 1) b c) :=
    funext fun v => (minusForm_apply n K b c v).symm
  have := card_conjClasses_omega_le (minusForm K (n - 1) b c) (nondegOn_minusForm K (n - 1) b c hirr)
    (by rw [← e]; exact statedOmega_relIndex_le_quadMinus K hn hirr)
  rw [← e] at this
  simpa using this

end OmegaFamilies

section Final

/-- Arithmetic helper: for `Q ≥ 2`, `(4 Q^a)^m ≤ Q^((a+2) m)`. -/
theorem four_mul_pow_le {Q : ℕ} (hQ : 2 ≤ Q) (a m : ℕ) : (4 * Q ^ a) ^ m ≤ Q ^ ((a + 2) * m) := by
  have h1 : 4 * Q ^ a ≤ Q ^ (a + 2) :=
    calc 4 * Q ^ a ≤ Q ^ 2 * Q ^ a := Nat.mul_le_mul_right _ (by nlinarith)
      _ = Q ^ (a + 2) := by rw [pow_add, mul_comm]
  calc (4 * Q ^ a) ^ m ≤ (Q ^ (a + 2)) ^ m := Nat.pow_le_pow_left h1 m
    _ = Q ^ ((a + 2) * m) := (pow_mul _ _ _).symm

/-- A group isomorphic to the quotient `StatedProj H` of `H ≤ GL` by scalars has at most as many
conjugacy classes as `H`. -/
theorem card_conjClasses_stated_quotient_le {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [Field K] [Finite K] {G : Type} [Group G] (H : Subgroup (GL ι K))
    (e : G ≃* StatedProj H) :
    Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses H) := by
  rw [card_conjClasses_congr e]
  exact card_conjClasses_quotient_le ((StatedScalars ι K).subgroupOf H)

/-- **Class numbers of classical groups**: every `StatedClassicalModel G t n p f` has at most
`(p^f)^(16 (n+1))` conjugacy classes. -/
theorem card_conjClasses_statedClassical_le {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (h : StatedClassicalModel G t n p f) :
    Nat.card (ConjClasses G) ≤ (p ^ f) ^ (16 * (n + 1)) := by
  obtain ⟨⟨hp, hf, hadm⟩, h⟩ := h
  have hQ : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  set Q := p ^ f with hQdef
  have hQ4 : 4 ≤ Q ^ 2 := by nlinarith
  have hmono : ∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b := fun a b hab => Nat.pow_le_pow_right (by omega) hab
  cases t <;> simp only at h hadm
  · -- PSL
    obtain ⟨K, _, _, hK, ⟨e⟩⟩ := h
    refine (card_conjClasses_stated_quotient_le _ e).trans ?_
    refine (card_conjClasses_statedSL_le n K).trans ?_
    rw [hK]
    calc Q * (2 * Q) ^ n ≤ Q * (Q ^ 2) ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) n)
      _ = Q ^ (2 * n + 1) := by rw [← pow_mul, pow_succ']
      _ ≤ _ := hmono _ _ (by omega)
  · -- PSU
    obtain ⟨K, _, _, hK, ⟨e⟩⟩ := h
    refine (card_conjClasses_stated_quotient_le _ e).trans ?_
    refine (card_conjClasses_statedSU_le n p f hp K hK).trans ?_
    calc Q ^ 2 * (4 * Q ^ 6) ^ n ≤ Q ^ 2 * Q ^ (8 * n) :=
          Nat.mul_le_mul_left _ (four_mul_pow_le hQ 6 n)
      _ = Q ^ (2 + 8 * n) := by rw [pow_add]
      _ ≤ _ := hmono _ _ (by omega)
  · -- PSp
    obtain ⟨K, _, _, hK, ⟨e⟩⟩ := h
    refine (card_conjClasses_stated_quotient_le _ e).trans ?_
    refine (card_conjClasses_statedSp_le n K).trans ?_
    rw [hK]
    refine (four_mul_pow_le hQ 3 (2 * n)).trans (hmono _ _ (by omega))
  · -- POmegaOdd
    obtain ⟨K, _, _, hK, ⟨e⟩⟩ := h
    have h2 : (2 : K) ≠ 0 := by
      intro h20
      haveI : Fintype K := Fintype.ofFinite K
      haveI : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h20)
      obtain ⟨m, -, hm⟩ := FiniteField.card K 2
      rw [Nat.card_eq_fintype_card, hm] at hK
      have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ (m : ℕ) from by
        rw [hK]; exact dvd_pow_self p (by omega))
      exact hadm.2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    refine (card_conjClasses_stated_quotient_le _ e).trans ?_
    refine (card_conjClasses_statedOmegaOdd_le n K hadm.1 h2).trans ?_
    rw [hK]
    calc 4 * (4 * Q ^ 4) ^ (n + (n + 1)) ≤ Q ^ 2 * Q ^ (6 * (n + (n + 1))) :=
          Nat.mul_le_mul hQ4 (four_mul_pow_le hQ 4 _)
      _ = Q ^ (2 + 6 * (n + (n + 1))) := by rw [pow_add]
      _ ≤ _ := hmono _ _ (by omega)
  · -- POmegaPlus
    obtain ⟨K, _, _, hK, ⟨e⟩⟩ := h
    refine (card_conjClasses_stated_quotient_le _ e).trans ?_
    refine (card_conjClasses_statedOmegaPlus_le n K hadm).trans ?_
    rw [hK]
    calc 4 * (4 * Q ^ 4) ^ (n + n) ≤ Q ^ 2 * Q ^ (6 * (n + n)) :=
          Nat.mul_le_mul hQ4 (four_mul_pow_le hQ 4 _)
      _ = Q ^ (2 + 6 * (n + n)) := by rw [pow_add]
      _ ≤ _ := hmono _ _ (by omega)
  · -- POmegaMinus
    obtain ⟨K, _, _, hK, b, c, hirr, ⟨e⟩⟩ := h
    refine (card_conjClasses_stated_quotient_le _ e).trans ?_
    refine (card_conjClasses_statedOmegaMinus_le n K hadm b c hirr).trans ?_
    rw [hK]
    calc 4 * (4 * Q ^ 4) ^ (n - 1 + (n - 1 + 2)) ≤ Q ^ 2 * Q ^ (6 * (n - 1 + (n - 1 + 2))) :=
          Nat.mul_le_mul hQ4 (four_mul_pow_le hQ 4 _)
      _ = Q ^ (2 + 6 * (n - 1 + (n - 1 + 2))) := by rw [pow_add]
      _ ≤ _ := hmono _ _ (by omega)
  all_goals exact h.elim

end Final

end NikolovSegal.KeyThm.T1.ClassNum
