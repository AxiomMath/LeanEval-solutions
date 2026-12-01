module

public import LeanEval.Ore.Lie.POmegaPlus.Two.Classify

/-!
# Commutators of isometries of `(M₂(K), det)` act by `X ↦ aXb` with `det a = det b = 1`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix
open scoped commutatorElement

variable {K : Type} [Field K]

/-- `X` or `Xᵀ`. -/
@[expose] def trB (ε : Bool) (X : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 2) (Fin 2) K :=
  if ε then Xᵀ else X

/-- The matrix `x` acts on `K²⊗K²` by `X ↦ a · trB ε X · b`. -/
@[expose] def Acts (x : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K)
    (a b : Matrix (Fin 2) (Fin 2) K) (ε : Bool) : Prop :=
  ∀ v, x *ᵥ v = ofM (a * trB ε (toM v) * b)

theorem Acts.mul {x y : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K} {a b a' b' : Matrix (Fin 2) (Fin 2) K}
    {ε ε' : Bool} (hx : Acts x a b ε) (hy : Acts y a' b' ε') :
    Acts (x * y) (if ε then a * b'ᵀ else a * a') (if ε then a'ᵀ * b else b' * b) (xor ε ε') := by
  intro v
  rw [← Matrix.mulVec_mulVec, hy, hx, toM_ofM]
  cases ε <;> cases ε' <;> simp [trB, Matrix.transpose_mul, Matrix.mul_assoc]

theorem Acts.one : Acts (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) 1 1 false := by
  intro v; simp [trB, ofM_toM]

theorem Acts.inv {x : GL (Fin 2 ⊕ Fin 2) K} {a b : Matrix (Fin 2) (Fin 2) K} {ε : Bool}
    (hx : Acts (x : Matrix _ _ K) a b ε) (ha : IsUnit a.det) (hb : IsUnit b.det) :
    Acts ((x⁻¹ : GL (Fin 2 ⊕ Fin 2) K) : Matrix _ _ K) (if ε then (b⁻¹)ᵀ else a⁻¹)
      (if ε then (a⁻¹)ᵀ else b⁻¹) ε := by
  intro v
  have hai : a * a⁻¹ = 1 := Matrix.mul_nonsing_inv a ha
  have hbi : b⁻¹ * b = 1 := Matrix.nonsing_inv_mul b hb
  have hai' : a⁻¹ * a = 1 := Matrix.nonsing_inv_mul a ha
  have hbi' : b * b⁻¹ = 1 := Matrix.mul_nonsing_inv b hb
  set u := ofM ((if ε then (b⁻¹)ᵀ else a⁻¹) * trB ε (toM v) * (if ε then (a⁻¹)ᵀ else b⁻¹)) with hu
  have h1 : (x : Matrix _ _ K) *ᵥ u = v := by
    rw [hx, hu, toM_ofM]
    have : a * trB ε ((if ε then (b⁻¹)ᵀ else a⁻¹) * trB ε (toM v) * (if ε then (a⁻¹)ᵀ else b⁻¹)) * b
        = toM v := by
      cases ε
      · simp only [trB, Bool.false_eq_true, if_false, Matrix.mul_assoc, hbi, Matrix.mul_one]
        rw [← Matrix.mul_assoc a a⁻¹, hai, Matrix.one_mul]
      · simp only [trB, if_true, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          hbi, Matrix.mul_one]
        rw [← Matrix.mul_assoc a a⁻¹, hai, Matrix.one_mul]
    rw [this, ofM_toM]
  have h2 : ((x⁻¹ : GL (Fin 2 ⊕ Fin 2) K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) *ᵥ v = u := by
    conv_lhs => rw [← h1]
    rw [Matrix.mulVec_mulVec]
    have : ((x⁻¹ : GL (Fin 2 ⊕ Fin 2) K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) *
        (x : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) = 1 := Units.inv_mul x
    rw [this, Matrix.one_mulVec]
  exact h2

theorem det_of_acts {z : GL (Fin 2 ⊕ Fin 2) K} (hz : z ∈ isoGrp (StatedQuadPlus 2 K))
    {A B : Matrix (Fin 2) (Fin 2) K} (h : Acts (z : Matrix _ _ K) A B false) :
    A.det * B.det = 1 := by
  have h1 := (mem_isoGrp_iff _ _).1 hz (ofM 1)
  rw [quad_eq_det, quad_eq_det, toM_ofM, h, toM_ofM] at h1
  simpa [trB, Matrix.det_mul, toM_ofM] using h1

/-- The subgroup of `GL` acting by `X ↦ aXb`, `a, b ∈ SL₂`. -/
@[expose] def Nsub : Subgroup (GL (Fin 2 ⊕ Fin 2) K) where
  carrier := {g | ∃ a b : Matrix (Fin 2) (Fin 2) K, a.det = 1 ∧ b.det = 1 ∧
    Acts (g : Matrix _ _ K) a b false}
  one_mem' := ⟨1, 1, by simp, by simp, by simpa using (Acts.one : Acts (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) 1 1 false)⟩
  mul_mem' := by
    rintro x y ⟨a, b, ha, hb, hx⟩ ⟨a', b', ha', hb', hy⟩
    refine ⟨a * a', b' * b, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul, ha, ha', one_mul]
    · rw [Matrix.det_mul, hb, hb', one_mul]
    · have := hx.mul hy
      simpa using this
  inv_mem' := by
    rintro x ⟨a, b, ha, hb, hx⟩
    refine ⟨a⁻¹, b⁻¹, ?_, ?_, ?_⟩
    · rw [Matrix.det_nonsing_inv, ha]; simp
    · rw [Matrix.det_nonsing_inv, hb]; simp
    · have := hx.inv (by rw [ha]; exact isUnit_one) (by rw [hb]; exact isUnit_one)
      simpa using this

theorem mem_Nsub_of_acts {z : GL (Fin 2 ⊕ Fin 2) K} (hz : z ∈ isoGrp (StatedQuadPlus 2 K))
    {A B : Matrix (Fin 2) (Fin 2) K} (h : Acts (z : Matrix _ _ K) A B false) (r : K)
    (hr : A.det = r * r) : z ∈ Nsub := by
  have hAB := det_of_acts hz h
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hr] at hAB; simp at hAB
  refine ⟨r⁻¹ • A, r • B, ?_, ?_, ?_⟩
  · rw [Matrix.det_smul, hr]; simp [Fintype.card_fin]; field_simp
  · have : B.det = (r * r)⁻¹ := by
      rw [hr] at hAB; field_simp at hAB ⊢; linear_combination hAB
    rw [Matrix.det_smul, this]; simp [Fintype.card_fin]; field_simp
  · intro v
    rw [h v]
    congr 1
    simp [trB, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr0]

theorem comm_mem_Nsub (x y : GL (Fin 2 ⊕ Fin 2) K) (hx : x ∈ isoGrp (StatedQuadPlus 2 K))
    (hy : y ∈ isoGrp (StatedQuadPlus 2 K)) : ⁅x, y⁆ ∈ Nsub := by
  obtain ⟨a, b, hab, hxa⟩ := classify (x : Matrix _ _ K) ((mem_isoGrp_iff _ _).1 hx)
  obtain ⟨a', b', hab', hya⟩ := classify (y : Matrix _ _ K) ((mem_isoGrp_iff _ _).1 hy)
  have hxz : ∃ ε, Acts (x : Matrix _ _ K) a b ε := by
    rcases hxa with h | h
    · exact ⟨false, by simpa [Acts, trB] using h⟩
    · exact ⟨true, by simpa [Acts, trB] using h⟩
  have hyz : ∃ ε, Acts (y : Matrix _ _ K) a' b' ε := by
    rcases hya with h | h
    · exact ⟨false, by simpa [Acts, trB] using h⟩
    · exact ⟨true, by simpa [Acts, trB] using h⟩
  obtain ⟨ε, hx'⟩ := hxz
  obtain ⟨ε', hy'⟩ := hyz
  have ua : IsUnit a.det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hab)
  have ub : IsUnit b.det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul_eq_one hab)
  have ua' : IsUnit a'.det := isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hab')
  have ub' : IsUnit b'.det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul_eq_one hab')
  have hxi := hx'.inv ua ub
  have hyi := hy'.inv ua' ub'
  have hz := ((hx'.mul hy').mul hxi).mul hyi
  have hzGL : ((⁅x, y⁆ : GL (Fin 2 ⊕ Fin 2) K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) =
      ((x : GL (Fin 2 ⊕ Fin 2) K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) *
        ((y : GL (Fin 2 ⊕ Fin 2) K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) *
        ((x⁻¹ : GL (Fin 2 ⊕ Fin 2) K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) *
        ((y⁻¹ : GL (Fin 2 ⊕ Fin 2) K) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) := by
    simp [commutatorElement_def]
  have hziso : ⁅x, y⁆ ∈ isoGrp (StatedQuadPlus 2 K) := by
    rw [commutatorElement_def]
    exact (isoGrp _).mul_mem ((isoGrp _).mul_mem ((isoGrp _).mul_mem hx hy) ((isoGrp _).inv_mem hx))
      ((isoGrp _).inv_mem hy)
  rw [← hzGL] at hz
  have hda : a.det ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hda' : a'.det ≠ 0 := left_ne_zero_of_mul_eq_one hab'
  have hb : b.det = a.det⁻¹ := eq_inv_of_mul_eq_one_right hab
  have hb' : b'.det = a'.det⁻¹ := eq_inv_of_mul_eq_one_right hab'
  have hdb' : b'.det ≠ 0 := by rw [hb']; exact inv_ne_zero hda'
  have hdb : b.det ≠ 0 := by rw [hb]; exact inv_ne_zero hda
  cases ε <;> cases ε' <;> simp at hz
  · refine mem_Nsub_of_acts hziso hz 1 ?_
    simp [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    field_simp
  · refine mem_Nsub_of_acts hziso hz a.det ?_
    simp [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
    rw [hb]; field_simp
  · refine mem_Nsub_of_acts hziso hz b'.det ?_
    simp [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
    rw [hb']; field_simp
  · refine mem_Nsub_of_acts hziso hz (a.det * b'.det) ?_
    simp [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
    rw [hb, hb']; field_simp

end CFSG.LeanEval.Ore
