module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Groups


/-!
# Forms families: basic facts, symplectic groups `Sp_{2n}(K)` (corpus model `StatedSp n K`)

`BLUEPRINT-MSForms.md` §4 (family data for `Ŝ = StatedSp n K`).  `B = matForm J id` with
`J = [[0, 1], [-1, 0]]` on `Fin n ⊕ Fin n`; the orbit group is the linear normaliser of `Sp`.

Main results: the form `spForm` is alternating and nondegenerate, `Sp` is its full isometry group
(`statedSp_eq_isomGL`), symplectic transvections lie in `Sp`, `Sp` is irreducible with scalar
commutant (`statedSp_irred`, `statedSp_scalarComm`), and similitudes normalise `Sp`
(`spNorm_of_isSimilitude`).
These files supply the symplectic case of the data (`FormFamilyData`, `LargeSimple`) needed to
apply the five natural schemes of `Schemes.lean` (Aschbacher 1984, cf. Kleidman–Liebeck ch. 4) in
the Mann–Shalev class bound used by Nikolov–Segal, Ann. Math. 165 (2007), arXiv 1102.3037.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

variable (n : ℕ) (K : Type) [Field K]

/-- The symplectic form of the corpus model `StatedSp n K`. -/
noncomputable def spForm : (Fin n ⊕ Fin n → K) →ₗ[K] (Fin n ⊕ Fin n → K) →ₗ[K] K :=
  matForm (Matrix.fromBlocks 0 1 (-1) 0) (RingHom.id K)

/-- The Gram matrix of the symplectic form. -/
abbrev spJ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.fromBlocks 0 1 (-1) 0

/-- The linear normaliser of `Sp` (orbit group). -/
def spNorm : Subgroup (GL (Fin n ⊕ Fin n) K) :=
  Subgroup.normalizer (StatedSp n K : Set (GL (Fin n ⊕ Fin n) K))

/-- The symplectic form is `u ⬝ᵥ J *ᵥ v`. -/
theorem spForm_apply (u v : Fin n ⊕ Fin n → K) :
    spForm n K u v = u ⬝ᵥ (spJ n K) *ᵥ v := by
  simp [spForm, matForm_apply]

/-- The Gram matrix `J` is skew-symmetric: `Jᵀ = -J`. -/
theorem spJ_transpose : (spJ n K)ᵀ = (-1 : K) • spJ n K := by
  simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_smul, Matrix.fromBlocks_neg]

/-- `J * (-J) = 1`, i.e. `J` is invertible. -/
theorem spJ_mul_neg :
    spJ n K *
      (-spJ n K) = 1 := by
  rw [mul_neg]
  simp [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

/-- The symplectic form is `(-1)`-hermitian with respect to the identity. -/
theorem spForm_herm : IsEpsHermitian (RingHom.id K) (-1) (spForm n K) :=
  isEpsHermitian_matForm_id _ (-1) (spJ_transpose n K) (by simp)

/-- The symplectic form is nondegenerate. -/
theorem spForm_nondeg : NondegOn (spForm n K) ⊤ :=
  nondegOn_matForm _ _ (spJ_mul_neg n K) (RingHom.id K) (fun _ => rfl)

/-- The symplectic form is alternating: `B(u, u) = 0`. -/
theorem spForm_self (u : Fin n ⊕ Fin n → K) : spForm n K u u = 0 := by
  rw [spForm_apply]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, mul_ite, mul_one, mul_neg, ite_mul, zero_mul]
  simp [Finset.mul_sum, mul_comm]

/-- The symplectic form is skew-symmetric: `B(v, u) = -B(u, v)`. -/
theorem spForm_swap (u v : Fin n ⊕ Fin n → K) : spForm n K v u = - spForm n K u v := by
  have := (spForm_herm n K).symm u v
  simpa using this

/-- The symplectic form is alternating (so lies in the alternating-or-hermitian kind). -/
theorem spForm_alt : IsAltOrHerm (RingHom.id K) (spForm n K) :=
  Or.inl ⟨rfl, spForm_self n K⟩

/-- `Sp` is the full isometry group of its form. -/
theorem statedSp_eq_isomGL : StatedSp n K = isomGL (spForm n K) := by
  set J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.fromBlocks 0 1 (-1) 0 with hJdef
  have hH : StatedSp n K =
      (isometryGroup (matForm J (RingHom.id K))).comap
        (glEquiv (ι := Fin n ⊕ Fin n) (K := K)).toMonoidHom := by
    unfold StatedSp
    refine closure_eq_of_carrier _ _ fun A => ?_
    change IsIsometry _ (glEquiv A) ↔ _
    rw [isIsometry_matForm_iff J (RingHom.id K) (fun _ => rfl)]
    simp
    exact Iff.rfl
  ext A
  rw [hH]
  change IsIsometry _ (glEquiv A) ↔ _
  simp only [IsIsometry, glEquiv_apply]
  rfl

/-- Elements of \`Sp\` have determinant one. -/
theorem statedSp_det (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K) :
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K).det = 1 := by
  have : StatedSp n K ≤ (Matrix.GeneralLinearGroup.det : GL (Fin n ⊕ Fin n) K →* Kˣ).ker := by
    unfold StatedSp
    refine (Subgroup.closure_le _).2 fun A hA => ?_
    have hJ : (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        -(Matrix.J (Fin n) K) := by
      simp [Matrix.J, Matrix.fromBlocks_neg]
    have hA'' : (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ᵀ * Matrix.J (Fin n) K * A =
        Matrix.J (Fin n) K := by
      have h := hA
      simp only [Set.mem_setOf_eq] at h
      rw [hJ] at h
      simpa using h
    have hA' : (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ∈
        Matrix.symplecticGroup (Fin n) K := SymplecticGroup.mem_iff'.2 hA''
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← Units.val_inj,
      Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
    exact SymplecticGroup.det_eq_one hA'
  have h : (Matrix.GeneralLinearGroup.det : GL (Fin n ⊕ Fin n) K →* Kˣ) g = 1 := this hg
  rw [← Matrix.GeneralLinearGroup.val_det_apply, h, Units.val_one]

/-- The symplectic transvection matrix `x ↦ x + B(x, v) v`. -/
noncomputable def spTransMat (v : Fin n ⊕ Fin n → K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  1 + Matrix.vecMulVec v ((spJ n K) *ᵥ v)

/-- The transvection matrix acts by `x ↦ x + B(x, v) v`. -/
theorem spTransMat_mulVec (v x : Fin n ⊕ Fin n → K) :
    spTransMat n K v *ᵥ x = x + spForm n K x v • v := by
  rw [spTransMat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, dotProduct_comm, ← spForm_apply]

/-- The transvection matrix has right inverse `1 - v (J v)ᵀ`. -/
theorem spTransMat_mul (v : Fin n ⊕ Fin n → K) :
    spTransMat n K v * (1 - Matrix.vecMulVec v
      ((spJ n K) *ᵥ v)) = 1 := by
  have h : Matrix.vecMulVec v ((spJ n K) *ᵥ v) *
      Matrix.vecMulVec v ((spJ n K) *ᵥ v) = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    have : ((spJ n K) *ᵥ v) ⬝ᵥ v = 0 := by
      rw [dotProduct_comm, ← spForm_apply, spForm_self]
    rw [this]; simp
  rw [spTransMat, add_mul, mul_sub, mul_sub, h]
  simp

/-- The transvection matrix has left inverse `1 - v (J v)ᵀ`. -/
theorem spTransMat_mul' (v : Fin n ⊕ Fin n → K) :
    (1 - Matrix.vecMulVec v
      ((spJ n K) *ᵥ v)) * spTransMat n K v = 1 := by
  have h : Matrix.vecMulVec v ((spJ n K) *ᵥ v) *
      Matrix.vecMulVec v ((spJ n K) *ᵥ v) = 0 := by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    have : ((spJ n K) *ᵥ v) ⬝ᵥ v = 0 := by
      rw [dotProduct_comm, ← spForm_apply, spForm_self]
    rw [this]; simp
  rw [spTransMat, mul_add, sub_mul, sub_mul, h]
  simp

/-- The symplectic transvection `x ↦ x + B(x, v) v` as an element of `GL`. -/
noncomputable def spTrans (v : Fin n ⊕ Fin n → K) : GL (Fin n ⊕ Fin n) K :=
  ⟨spTransMat n K v, 1 - Matrix.vecMulVec v
      ((spJ n K) *ᵥ v),
    spTransMat_mul n K v, spTransMat_mul' n K v⟩

/-- The transvection `spTrans v` acts by `x ↦ x + B(x, v) v`. -/
theorem spTrans_mulVec (v x : Fin n ⊕ Fin n → K) :
    (spTrans n K v : Matrix _ _ K) *ᵥ x = x + spForm n K x v • v :=
  spTransMat_mulVec n K v x

/-- Symplectic transvections lie in `Sp`. -/
theorem spTrans_mem (v : Fin n ⊕ Fin n → K) : spTrans n K v ∈ StatedSp n K := by
  rw [statedSp_eq_isomGL]
  intro x y
  rw [spTrans_mulVec, spTrans_mulVec]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    spForm_self, mul_zero, add_zero, RingHom.id_apply, LinearMap.map_smulₛₗ]
  rw [spForm_swap n K y v]
  ring

/-- `Sp_{2n}(K)` acts absolutely irreducibly (transvections `x ↦ x + a B(v, x) v`). -/
theorem statedSp_irred (hn : 1 ≤ n) : IsIrred (StatedSp n K) := by
  intro W hW
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  right
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have key : ∀ v, spForm n K w v ≠ 0 → v ∈ W := by
    intro v hv
    have h1 := hW _ (spTrans_mem n K v) w hwW
    rw [spTrans_mulVec] at h1
    have h2 := W.sub_mem h1 hwW
    have : w + spForm n K w v • v - w = spForm n K w v • v := by abel
    rw [this] at h2
    have := W.smul_mem (spForm n K w v)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hv, one_smul] at this
  have hy : ∃ y, spForm n K w y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hw0 (spForm_nondeg n K w trivial fun y _ => hcon y)
  obtain ⟨y, hy⟩ := hy
  rw [eq_top_iff]
  intro z _
  by_cases hz : spForm n K w z = 0
  · have hzy : spForm n K w (z + y) ≠ 0 := by rw [map_add, hz, zero_add]; exact hy
    have := W.sub_mem (key _ hzy) (key y hy)
    simpa using this
  · exact key z hz

/-- For `n ≥ 1`, the commutant of `Sp_{2n}(K)` consists of scalar matrices. -/
theorem statedSp_scalarComm (hn : 1 ≤ n) : IsScalarCommutant (StatedSp n K) := by
  intro X hX
  have hline : ∀ v, ∃ c : K, X *ᵥ v = c • v := by
    intro v
    by_cases hv : v = 0
    · exact ⟨0, by simp [hv]⟩
    have hx : ∃ x, spForm n K x v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hv (spForm_nondeg n K v trivial fun y _ => ?_)
      rw [spForm_swap, hcon y, neg_zero]
    obtain ⟨x, hx⟩ := hx
    have h1 : X * (spTrans n K v : Matrix _ _ K) = (spTrans n K v : Matrix _ _ K) * X :=
      hX _ (spTrans_mem n K v)
    have h2 := congrArg (fun M => M *ᵥ x) h1
    simp only [← Matrix.mulVec_mulVec, spTrans_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul] at h2
    -- h2 : X x + B(x,v) • X v = X x + B(X x, v) • v
    have h3 : spForm n K x v • (X *ᵥ v) = spForm n K (X *ᵥ x) v • v := add_left_cancel h2
    refine ⟨(spForm n K x v)⁻¹ * spForm n K (X *ᵥ x) v, ?_⟩
    rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hx, one_smul]
  have : ∀ v, ¬ LinearIndependent K ![v, (Matrix.toLin' X) v] := by
    intro v
    obtain ⟨c, hc⟩ := hline v
    rw [LinearIndependent.pair_iff]
    intro hli
    have := hli c (-1) (by simp [Matrix.toLin'_apply, hc])
    simpa using this.2
  obtain ⟨a, ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent this
  refine ⟨a, ?_⟩
  apply Matrix.toLin'.injective
  rw [ha]
  ext x : 1
  simp
  rfl

/-- Conjugation by a similitude of the symplectic form preserves `Sp`. -/
theorem spForm_conj_mem {g : GL (Fin n ⊕ Fin n) K} (hg : IsSimilitude (spForm n K) g)
    {h : GL (Fin n ⊕ Fin n) K} (hh : h ∈ StatedSp n K) : g * h * g⁻¹ ∈ StatedSp n K := by
  obtain ⟨c, hc, hgc⟩ := hg
  rw [statedSp_eq_isomGL] at hh ⊢
  intro u v
  have hgi : ∀ w : Fin n ⊕ Fin n → K, (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ (((g⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ w) = w := by
    intro w
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have h1 := hgc (((g⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ u) (((g⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ v)
  rw [hgi, hgi] at h1
  simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
  rw [hgc, hh, ← mul_right_inj' hc, ← h1]

/-- Similitudes of the symplectic form normalise `Sp`. -/
theorem spNorm_of_isSimilitude (g : GL (Fin n ⊕ Fin n) K) (hg : IsSimilitude (spForm n K) g) :
    g ∈ spNorm n K := by
  have hginv : IsSimilitude (spForm n K) g⁻¹ := by
    obtain ⟨c, hc, hgc⟩ := hg
    refine ⟨c⁻¹, inv_ne_zero hc, fun u v => ?_⟩
    have := hgc (((g⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ u) (((g⁻¹ : GL (Fin n ⊕ Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) *ᵥ v)
    simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [spNorm, Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => spForm_conj_mem n K hg hh, fun hh => ?_⟩
  have := spForm_conj_mem n K hginv hh
  simpa [mul_assoc] using this

end NikolovSegal.MS.Forms
