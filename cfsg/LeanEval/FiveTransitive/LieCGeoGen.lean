module

public import LeanEval.FiveTransitive.LieCGeoTv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.SumRootGeneration
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.TorusGeneration

public section

/-!
# Partner vectors, torus conjugation, generation of `P₁` by `E` and the transvections
-/

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open Matrix MulAction CFSG.Open CFSG.Applications.LeanEval.FiveTransitive.SpClass

set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] (k : ℕ)

/-- A nonzero `w ∈ W` has a partner `w'' ∈ W` with `B(w,w'') = 1`. -/
theorem exists_partner_W' {w : Fin (k + 1) ⊕ Fin (k + 1) → K} (hw : IsW k w) (hw0 : w ≠ 0) :
    ∃ w'', IsW k w'' ∧ B w w'' = 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext h)
  rcases i with j | j
  · have hj : j ≠ 0 := by rintro rfl; exact hi hw.1
    refine ⟨(w (Sum.inl j))⁻¹ • Pi.single (Sum.inr j) 1, ⟨?_, ?_⟩, ?_⟩
    · simp
    · simp [Pi.single_apply, hj.symm]
    · rw [B_eq]
      simp [Pi.single_apply, Finset.sum_ite_eq, hi]
  · have hj : j ≠ 0 := by rintro rfl; exact hi hw.2
    refine ⟨-(w (Sum.inr j))⁻¹ • Pi.single (Sum.inl j) 1, ⟨?_, ?_⟩, ?_⟩
    · simp [Pi.single_apply, hj.symm]
    · simp
    · rw [B_eq]
      simp [Pi.single_apply, Finset.sum_ite_eq, hi]

theorem B_W_e0 {w : Fin (k + 1) ⊕ Fin (k + 1) → K} (hw : IsW k w) : B w (e0 k K) = 0 := by
  rw [B_e0_right, hw.2]; simp

theorem B_e0_Wg {w : Fin (k + 1) ⊕ Fin (k + 1) → K} (hw : IsW k w) : B (e0 k K) w = 0 := by
  rw [B_e0_left, hw.2]

/-- The torus matrix scaling `w` by `c` and `w''` by `c⁻¹`. -/
@[expose] def torMat (w w'' : Fin (k + 1) ⊕ Fin (k + 1) → K) (c : K) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K :=
  1 + (c - 1) • Matrix.vecMulVec w (Jm (k + 1) K *ᵥ w'') -
    (c⁻¹ - 1) • Matrix.vecMulVec w'' (Jm (k + 1) K *ᵥ w)

theorem torMat_mulVec (w w'' x : Fin (k + 1) ⊕ Fin (k + 1) → K) (c : K) :
    torMat k w w'' c *ᵥ x = x + ((c - 1) * B x w'') • w + ((c⁻¹ - 1) * B w x) • w'' := by
  have hJ : ∀ v z : Fin (k + 1) ⊕ Fin (k + 1) → K, (Jm (k + 1) K *ᵥ v) ⬝ᵥ z = B z v :=
    fun v z => dotProduct_comm _ _
  rw [B_skew w x]
  simp only [torMat, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, vmv_mulVec, hJ,
    Matrix.one_mulVec]
  module

variable {k} in
theorem tor_isometry {w w'' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hB : B w w'' = 1) {c : K} (hc : c ≠ 0)
    (x y : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    B (torMat k w w'' c *ᵥ x) (torMat k w w'' c *ᵥ y) = B x y := by
  have h1 : B w'' w = -1 := by rw [B_skew, hB]
  rw [torMat_mulVec, torMat_mulVec]
  simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, B_self, hB, h1]
  rw [B_skew w x, B_skew w y, B_skew w'' y]
  field_simp
  ring

variable {k} in
theorem tor_B_w'' {w w'' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hB : B w w'' = 1) (c : K)
    (y : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    B (torMat k w w'' c *ᵥ y) w'' = c * B y w'' := by
  rw [torMat_mulVec]
  simp only [B_add_left, B_smul_left, B_self, hB]
  ring

variable {k} in
theorem tor_B_w {w w'' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hB : B w w'' = 1) (c : K)
    (y : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    B w (torMat k w w'' c *ᵥ y) = c⁻¹ * B w y := by
  rw [torMat_mulVec]
  simp only [B_add_right, B_smul_right, B_self, hB]
  ring

variable {k} in
theorem tor_w {w w'' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hB : B w w'' = 1) {c : K} (hc : c ≠ 0) :
    torMat k w w'' c *ᵥ w = c • w := by
  have h1 : B w'' w = -1 := by rw [B_skew, hB]
  rw [torMat_mulVec]
  simp only [B_self, hB, h1, mul_zero, zero_smul, add_zero]
  module

variable {k} in
theorem tor_w'' {w w'' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hB : B w w'' = 1) {c : K} (hc : c ≠ 0) :
    torMat k w w'' c *ᵥ w'' = c⁻¹ • w'' := by
  rw [torMat_mulVec]
  simp only [B_self, hB, mul_zero, zero_smul, add_zero, mul_one]
  module

variable {k} in
theorem tor_mul {w w'' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hB : B w w'' = 1) {c : K} (hc : c ≠ 0) :
    torMat k w w'' c * torMat k w w'' c⁻¹ = 1 := by
  apply matrix_ext_mulVec; intro x
  rw [← Matrix.mulVec_mulVec, torMat_mulVec _ _ _ x c⁻¹, Matrix.one_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, tor_w hB hc, tor_w'' hB hc, torMat_mulVec k w w'' x c,
    inv_inv]
  match_scalars <;> field_simp <;> ring

theorem tvLift_smul (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (c a : K) :
    tvLift k (c • w) a = tvLift k w (c ^ 2 * a) := by
  apply Subtype.ext; apply Units.ext
  apply matrix_ext_mulVec; intro x
  show (tvLift k (c • w) a).1.val *ᵥ x = (tvLift k w (c ^ 2 * a)).1.val *ᵥ x
  rw [tvLift_mulVec, tvLift_mulVec, B_smul_right]
  module

/-- The torus element `x ↦ x + (c-1) B(x,w'') w + (c⁻¹-1) B(w,x) w''` (scales `w` by `c`, `w''` by `c⁻¹`)
lies in `P₁` and conjugates `t_{w,a}` to `t_{w,c²a}`. -/
theorem torus_conj' {w w'' : Fin (k + 1) ⊕ Fin (k + 1) → K} (hw : IsW k w) (hw'' : IsW k w'')
    (hB : B w w'' = 1) (c : Kˣ) (a : K) :
    ∃ h ∈ P1g k K, h * tvLift k w a * h⁻¹ = tvLift k w ((c : K) ^ 2 * a) := by
  have hc : (c : K) ≠ 0 := c.ne_zero
  have hc' : ((c : K)⁻¹) ≠ 0 := inv_ne_zero hc
  let g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K :=
    ⟨torMat k w w'' c, torMat k w w'' (c : K)⁻¹, tor_mul hB hc, by
      have := tor_mul hB hc'; rwa [inv_inv] at this⟩
  have hg : g ∈ isoSp (k + 1) K := fun x y => tor_isometry hB hc x y
  let h : StatedSp (k + 1) K := ⟨g, by rw [statedSp_eq]; exact hg⟩
  have hhw : vact k h w = (c : K) • w := tor_w hB hc
  have hh0 : h ∈ P1g k K := by
    show vact k h _ = _
    show torMat k w w'' c *ᵥ e0 k K = e0 k K
    rw [torMat_mulVec, B_e0_Wg k hw'', B_W_e0 k hw]
    simp
  refine ⟨h, hh0, ?_⟩
  rw [conj_tvLift, hhw, tvLift_smul]

/-! ### The Levi factor `Sp(2k) ≤ Sp(2(k+1))` fixing `e₀`, `f₀` -/

/-- Splitting `Fin (k+1) ⊕ Fin (k+1)` into the `W`-coordinates and the `e₀, f₀`-coordinates. -/
@[expose] def sig (k : ℕ) : (Fin (k + 1) ⊕ Fin (k + 1)) ≃ (Fin k ⊕ Fin k) ⊕ (Unit ⊕ Unit) :=
  (Equiv.sumCongr ((finSuccEquiv k).trans (Equiv.optionEquivSumPUnit (Fin k)))
    ((finSuccEquiv k).trans (Equiv.optionEquivSumPUnit (Fin k)))).trans
    (Equiv.sumSumSumComm _ _ _ _)

/-- The embedding of the `W`-coordinates. -/
@[expose] def eps (k : ℕ) : Fin k ⊕ Fin k → Fin (k + 1) ⊕ Fin (k + 1) := Sum.map Fin.succ Fin.succ

variable {k}

theorem sig_symm_inl (a : Fin k ⊕ Fin k) : (sig k).symm (Sum.inl a) = eps k a := by
  rcases a with a | a <;> simp [sig, eps, Equiv.sumSumSumComm]

theorem sig_symm_e0 : (sig k).symm (Sum.inr (Sum.inl ())) = Sum.inl 0 := by
  simp [sig, Equiv.sumSumSumComm]

theorem sig_symm_f0 : (sig k).symm (Sum.inr (Sum.inr ())) = Sum.inr 0 := by
  simp [sig, Equiv.sumSumSumComm]

theorem sig_e0 : sig k (Sum.inl 0) = Sum.inr (Sum.inl ()) := by
  rw [← sig_symm_e0, Equiv.apply_symm_apply]

theorem sig_f0 : sig k (Sum.inr 0) = Sum.inr (Sum.inr ()) := by
  rw [← sig_symm_f0, Equiv.apply_symm_apply]

theorem sig_eps (a : Fin k ⊕ Fin k) : sig k (eps k a) = Sum.inl a := by
  rw [← sig_symm_inl, Equiv.apply_symm_apply]

/-- `A` acting on the `W`-coordinates, identity on `e₀, f₀`. -/
@[expose] def liM (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K :=
  (Matrix.fromBlocks A 0 0 1).submatrix (sig k) (sig k)

theorem liM_mul (A A' : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) :
    liM (A * A') = liM A * liM A' := by
  unfold liM
  rw [Matrix.submatrix_mul_equiv]
  simp [Matrix.fromBlocks_multiply]

theorem liM_one : liM (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) = 1 := by
  simp [liM]

theorem liM_mulVec_eps (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (x : Fin (k + 1) ⊕ Fin (k + 1) → K)
    (a : Fin k ⊕ Fin k) : (liM A *ᵥ x) (eps k a) = (A *ᵥ (x ∘ eps k)) a := by
  rw [liM, Matrix.submatrix_mulVec_equiv]
  have h : (x ∘ (sig k).symm) ∘ Sum.inl = x ∘ eps k := by funext b; simp [sig_symm_inl]
  simp [Function.comp, sig_eps, Matrix.fromBlocks_mulVec]
  rw [h]

theorem liM_mulVec_e0 (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (x : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    (liM A *ᵥ x) (Sum.inl 0) = x (Sum.inl 0) := by
  rw [liM, Matrix.submatrix_mulVec_equiv]
  simp [Function.comp, sig_e0, Matrix.fromBlocks_mulVec, sig_symm_e0, sig_symm_f0]

theorem liM_mulVec_f0 (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) (x : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    (liM A *ᵥ x) (Sum.inr 0) = x (Sum.inr 0) := by
  rw [liM, Matrix.submatrix_mulVec_equiv]
  simp [Function.comp, sig_f0, Matrix.fromBlocks_mulVec, sig_symm_e0, sig_symm_f0]

theorem liM_injective : Function.Injective (liM (k := k) (K := K)) := by
  intro A A' h
  ext a b
  have := congrFun (congrFun h (eps k a)) (eps k b)
  simpa [liM, sig_eps] using this

/-- `B` splits along `sig`. -/
theorem B_split (x y : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    B x y = B (x ∘ eps k) (y ∘ eps k) + (x (Sum.inl 0) * y (Sum.inr 0) - x (Sum.inr 0) * y (Sum.inl 0)) := by
  rw [B_eq, B_eq, Fin.sum_univ_succ]
  simp [eps, add_comm]

/-- `liM` as a monoid homomorphism. -/
@[expose] def liHom : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K →*
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K where
  toFun := liM
  map_one' := liM_one
  map_mul' := liM_mul

/-- `liM` on `GL`. -/
@[expose] def liG : GL (Fin k ⊕ Fin k) K →* GL (Fin (k + 1) ⊕ Fin (k + 1)) K := Units.map liHom

theorem liG_val (A : GL (Fin k ⊕ Fin k) K) : (liG A).val = liM A.val := rfl

theorem liG_mem {A : GL (Fin k ⊕ Fin k) K} (hA : A ∈ isoSp k K) : liG A ∈ isoSp (k + 1) K := by
  intro x y
  rw [liG_val, B_split (liM A.val *ᵥ x), B_split x]
  have h : ∀ z : Fin (k + 1) ⊕ Fin (k + 1) → K, (liM A.val *ᵥ z) ∘ eps k = A.val *ᵥ (z ∘ eps k) := by
    intro z; funext a; exact liM_mulVec_eps _ z a
  rw [h x, h y, hA, liM_mulVec_e0, liM_mulVec_e0, liM_mulVec_f0, liM_mulVec_f0]

theorem glsp_le_isoSp {A : GL (Fin k ⊕ Fin k) K} (hA : A ∈ TauCeti.GLSymplectic (Fin k) K) :
    A ∈ isoSp k K := by
  rw [TauCeti.GLSymplectic.mem_iff'] at hA
  rw [mem_isoSp, ← mulVec_form_iff]
  have hJ : Jm k K = -Matrix.J (Fin k) K := by
    simp [Jm, Matrix.J, Matrix.fromBlocks_neg]
  rw [hJ, Matrix.mul_neg, Matrix.neg_mul, hA]

/-! ### Transvections of the Levi factor -/

/-- `x ↦ x + a B(x,w) w` on `K^{Fin k ⊕ Fin k}`. -/
@[expose] def tvk (w : Fin k ⊕ Fin k → K) (a : K) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K :=
  1 + a • Matrix.vecMulVec w (Jm k K *ᵥ w)

theorem tvk_mulVec (w x : Fin k ⊕ Fin k → K) (a : K) : tvk w a *ᵥ x = x + (a * B x w) • w := by
  simp [tvk, Matrix.add_mulVec, Matrix.smul_mulVec, vmv_mulVec, B, dotProduct_comm, mul_smul]

/-- Extension by zero to the `e₀, f₀` coordinates. -/
@[expose] def extv (w : Fin k ⊕ Fin k → K) : Fin (k + 1) ⊕ Fin (k + 1) → K :=
  fun i => Sum.elim w (fun _ => 0) (sig k i)

theorem extv_eps (w : Fin k ⊕ Fin k → K) (a : Fin k ⊕ Fin k) : extv w (eps k a) = w a := by
  simp [extv, sig_eps]

theorem extv_isW (w : Fin k ⊕ Fin k → K) : IsW k (extv w) := by
  simp [IsW, extv, sig_e0, sig_f0]

theorem X_induction (P : Fin (k + 1) ⊕ Fin (k + 1) → Prop) (h1 : ∀ a, P (eps k a))
    (h0 : P (Sum.inl 0)) (hf : P (Sum.inr 0)) : ∀ i, P i := by
  intro i
  have : i = (sig k).symm (sig k i) := by simp
  rw [this]
  rcases sig k i with a | (⟨⟩ | ⟨⟩)
  · rw [sig_symm_inl]; exact h1 a
  · rw [sig_symm_e0]; exact h0
  · rw [sig_symm_f0]; exact hf

theorem B_extv (x : Fin (k + 1) ⊕ Fin (k + 1) → K) (w : Fin k ⊕ Fin k → K) :
    B x (extv w) = B (x ∘ eps k) w := by
  rw [B_split]
  have h1 : (extv w) ∘ eps k = w := by funext a; exact extv_eps w a
  have h2 := (extv_isW (k := k) w)
  rw [h1, h2.1, h2.2]; ring

theorem liM_tvk (w : Fin k ⊕ Fin k → K) (a : K) :
    liM (tvk w a) = tvLMat k (extv w) a := by
  apply matrix_ext_mulVec; intro x
  funext i
  refine X_induction (fun i => (liM (tvk w a) *ᵥ x) i = (tvLMat k (extv w) a *ᵥ x) i)
    (fun b => ?_) ?_ ?_ i
  · rw [liM_mulVec_eps, tvk_mulVec, tvLMat_mulVec, B_extv]
    simp [extv_eps]
  · rw [liM_mulVec_e0, tvLMat_mulVec, Pi.add_apply, Pi.smul_apply, (extv_isW w).1]; simp
  · rw [liM_mulVec_f0, tvLMat_mulVec, Pi.add_apply, Pi.smul_apply, (extv_isW w).2]; simp

/-! ### Root elements of `Sp(2k)` as transvections -/

theorem transvection_mulVec_single' {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (c : K)
    (x : ι → K) : Matrix.transvection i j c *ᵥ x = x + (c * x j) • Pi.single i 1 := by
  ext l
  by_cases hl : l = i
  · subst hl
    simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec]
  · simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec, hl]

theorem B_single_inl {n : ℕ} (y : Fin n ⊕ Fin n → K) (i : Fin n) :
    B y (Pi.single (Sum.inl i) 1) = - y (Sum.inr i) := by
  rw [B_eq]; simp [Pi.single_apply]

theorem B_single_inr {n : ℕ} (y : Fin n ⊕ Fin n → K) (i : Fin n) :
    B y (Pi.single (Sum.inr i) 1) = y (Sum.inl i) := by
  rw [B_eq]; simp [Pi.single_apply]

theorem root_pos (i : Fin k) (c : K) :
    Matrix.transvection (Sum.inl i : Fin k ⊕ Fin k) (Sum.inr i) c = tvk (Pi.single (Sum.inl i) 1) (-c) := by
  apply matrix_ext_mulVec; intro x
  rw [transvection_mulVec_single', tvk_mulVec, B_single_inl]
  simp

theorem root_neg (i : Fin k) (c : K) :
    Matrix.transvection (Sum.inr i : Fin k ⊕ Fin k) (Sum.inl i) c = tvk (Pi.single (Sum.inr i) 1) c := by
  apply matrix_ext_mulVec; intro x
  rw [transvection_mulVec_single', tvk_mulVec, B_single_inr]

theorem root_diff {i j : Fin k} (hij : i ≠ j) (c : K) :
    Matrix.transvection (Sum.inl i : Fin k ⊕ Fin k) (Sum.inl j) c *
        Matrix.transvection (Sum.inr j : Fin k ⊕ Fin k) (Sum.inr i) (-c) =
      tvk (Pi.single (Sum.inl i) 1 + Pi.single (Sum.inr j) 1) c * tvk (Pi.single (Sum.inl i) 1) (-c) *
        tvk (Pi.single (Sum.inr j) 1) (-c) := by
  apply matrix_ext_mulVec; intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [tvk_mulVec (Pi.single (Sum.inr j) 1), tvk_mulVec (Pi.single (Sum.inl i) 1), tvk_mulVec,
    transvection_mulVec_single', transvection_mulVec_single']
  simp only [B_add_right, B_add_left, B_smul_left, B_single_inl, B_single_inr, B_self]
  funext p
  rcases p with m | m <;> by_cases hmi : m = i <;> by_cases hmj : m = j <;>
    simp [Pi.single_apply, hmi, hmj, hij, hij.symm] <;> ring

section Levi

open TauCeti.GLSymplecticFin

theorem phi_pos (i : Fin k) (c : K) :
    (((mulEquivGLSymplectic k K (positiveLongRootTransvectionUnit i c) :
        TauCeti.GLSymplectic (Fin k) K) : GL (Fin k ⊕ Fin k) K) :
          Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) =
      Matrix.transvection (Sum.inl i : Fin k ⊕ Fin k) (Sum.inr i) c := by
  rw [coe_mulEquivGLSymplectic, coe_positiveLongRootTransvectionUnit,
    reindexGL_transvectionUnit (Sum.inl i) (Sum.inr i) Sum.inl_ne_inr c, TauCeti.coe_transvectionUnit]

theorem phi_neg (i : Fin k) (c : K) :
    (((mulEquivGLSymplectic k K (negativeLongRootTransvectionUnit i c) :
        TauCeti.GLSymplectic (Fin k) K) : GL (Fin k ⊕ Fin k) K) :
          Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) =
      Matrix.transvection (Sum.inr i : Fin k ⊕ Fin k) (Sum.inl i) c := by
  rw [coe_mulEquivGLSymplectic, coe_negativeLongRootTransvectionUnit,
    reindexGL_transvectionUnit (Sum.inr i) (Sum.inl i) Sum.inr_ne_inl c, TauCeti.coe_transvectionUnit]

theorem phi_diff {i j : Fin k} (hij : i ≠ j) (c : K) :
    (((mulEquivGLSymplectic k K (differenceShortRootUnit hij c) :
        TauCeti.GLSymplectic (Fin k) K) : GL (Fin k ⊕ Fin k) K) :
          Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K) =
      Matrix.transvection (Sum.inl i : Fin k ⊕ Fin k) (Sum.inl j) c *
        Matrix.transvection (Sum.inr j : Fin k ⊕ Fin k) (Sum.inr i) (-c) := by
  rw [coe_mulEquivGLSymplectic, coe_differenceShortRootUnit, map_mul,
    reindexGL_transvectionUnit (Sum.inl i) (Sum.inl j) (Sum.inl_injective.ne hij) c,
    reindexGL_transvectionUnit (Sum.inr j) (Sum.inr i) (Sum.inr_injective.ne hij.symm) (-c),
    Units.val_mul, TauCeti.coe_transvectionUnit, TauCeti.coe_transvectionUnit]

/-- The Levi factor `Sp(2k) ≤ Sp(2(k+1))` lies in any subgroup containing all `t_{w,a}`, `w ∈ W`. -/
theorem levi_gen (Hg : Subgroup (GL (Fin (k + 1) ⊕ Fin (k + 1)) K))
    (hT : ∀ w, IsW k w → ∀ a, ((tvLift k w a : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K) ∈ Hg) :
    ∀ A ∈ TauCeti.GLSymplectic (Fin k) K, liG A ∈ Hg := by
  let φ := mulEquivGLSymplectic k K
  let f : TauCeti.GLSymplecticFin k K →* GL (Fin (k + 1) ⊕ Fin (k + 1)) K :=
    liG.comp ((TauCeti.GLSymplectic (Fin k) K).subtype.comp φ.toMonoidHom)
  have hf : ∀ M, (f M).val = liM ((φ M : GL (Fin k ⊕ Fin k) K).val) := fun M => rfl
  have hval : ∀ (v : Fin k ⊕ Fin k → K) (a : K),
      (((tvLift k (extv v) a : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K)).val =
        liM (tvk v a) := fun v a => (liM_tvk v a).symm
  have hpos : ∀ (i : Fin k) (c : K), positiveLongRootTransvectionUnit i c ∈ Hg.comap f := by
    intro i c
    rw [Subgroup.mem_comap]
    have : f (positiveLongRootTransvectionUnit i c) =
        ((tvLift k (extv (Pi.single (Sum.inl i) 1)) (-c) : StatedSp (k + 1) K) :
          GL (Fin (k + 1) ⊕ Fin (k + 1)) K) := by
      apply Units.ext
      rw [hf, phi_pos, root_pos, hval]
    rw [this]; exact hT _ (extv_isW _) _
  have hneg : ∀ (i : Fin k) (c : K), negativeLongRootTransvectionUnit i c ∈ Hg.comap f := by
    intro i c
    rw [Subgroup.mem_comap]
    have : f (negativeLongRootTransvectionUnit i c) =
        ((tvLift k (extv (Pi.single (Sum.inr i) 1)) c : StatedSp (k + 1) K) :
          GL (Fin (k + 1) ⊕ Fin (k + 1)) K) := by
      apply Units.ext
      rw [hf, phi_neg, root_neg, hval]
    rw [this]; exact hT _ (extv_isW _) _
  have hdiff : ∀ {i j : Fin k} (hij : i ≠ j) (c : K), differenceShortRootUnit hij c ∈ Hg.comap f := by
    intro i j hij c
    rw [Subgroup.mem_comap]
    have : f (differenceShortRootUnit hij c) =
        ((tvLift k (extv (Pi.single (Sum.inl i) 1 + Pi.single (Sum.inr j) 1)) c : StatedSp (k + 1) K) :
          GL (Fin (k + 1) ⊕ Fin (k + 1)) K) *
        ((tvLift k (extv (Pi.single (Sum.inl i) 1)) (-c) : StatedSp (k + 1) K) :
          GL (Fin (k + 1) ⊕ Fin (k + 1)) K) *
        ((tvLift k (extv (Pi.single (Sum.inr j) 1)) (-c) : StatedSp (k + 1) K) :
          GL (Fin (k + 1) ⊕ Fin (k + 1)) K) := by
      apply Units.ext
      rw [hf, phi_diff hij, root_diff hij, Units.val_mul, Units.val_mul, hval, hval, hval, liM_mul, liM_mul]
    rw [this]
    exact Hg.mul_mem (Hg.mul_mem (hT _ (extv_isW _) _) (hT _ (extv_isW _) _)) (hT _ (extv_isW _) _)
  have htop : Hg.comap f = ⊤ :=
    eq_top_of_root_subgroups _ (rootSubgroupHom_mem_of_difference_long _ hdiff hpos hneg)
  intro A hA
  have h1 : f (φ.symm ⟨A, hA⟩) ∈ Hg := by
    have : φ.symm ⟨A, hA⟩ ∈ Hg.comap f := by rw [htop]; trivial
    exact this
  have h2 : f (φ.symm ⟨A, hA⟩) = liG A := by
    show liG (((φ (φ.symm ⟨A, hA⟩) : TauCeti.GLSymplectic (Fin k) K)) : GL (Fin k ⊕ Fin k) K) = _
    rw [MulEquiv.apply_symm_apply]
  rwa [h2] at h1

end Levi

/-! ### Isometries fixing `e₀`, `f₀` come from the Levi factor -/

theorem isoSp_le_glsp {A : GL (Fin k ⊕ Fin k) K} (hA : A ∈ isoSp k K) :
    A ∈ TauCeti.GLSymplectic (Fin k) K := by
  rw [mem_isoSp, ← mulVec_form_iff] at hA
  rw [TauCeti.GLSymplectic.mem_iff']
  have hJ : Jm k K = -Matrix.J (Fin k) K := by
    simp [Jm, Matrix.J, Matrix.fromBlocks_neg]
  rw [hJ, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at hA
  exact hA

theorem fix_coords {h : GL (Fin (k + 1) ⊕ Fin (k + 1)) K} (hh : h ∈ isoSp (k + 1) K)
    (h0 : h.val *ᵥ e0 k K = e0 k K) (hf : h.val *ᵥ f0 k = f0 k) (x : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    (h.val *ᵥ x) (Sum.inl 0) = x (Sum.inl 0) ∧ (h.val *ᵥ x) (Sum.inr 0) = x (Sum.inr 0) := by
  have e1 : e0 k K = Pi.single (Sum.inl 0) 1 := rfl
  have e2 : f0 k = (Pi.single (Sum.inr 0) 1 : Fin (k + 1) ⊕ Fin (k + 1) → K) := rfl
  constructor
  · have := hh x (f0 k)
    rw [hf, e2, B_single_inr, B_single_inr] at this
    exact this
  · have := hh x (e0 k K)
    rw [h0, e1, B_single_inl, B_single_inl] at this
    exact neg_inj.mp this

theorem eq_liM {h : GL (Fin (k + 1) ⊕ Fin (k + 1)) K} (hh : h ∈ isoSp (k + 1) K)
    (h0 : h.val *ᵥ e0 k K = e0 k K) (hf : h.val *ᵥ f0 k = f0 k) :
    h.val = liM (Matrix.of fun a b => h.val (eps k a) (eps k b)) := by
  apply matrix_ext_mulVec; intro x
  funext i
  refine X_induction (fun i => (h.val *ᵥ x) i = (liM (Matrix.of fun a b => h.val (eps k a) (eps k b)) *ᵥ x) i)
    (fun a => ?_) ?_ ?_ i
  · rw [liM_mulVec_eps]
    have c0 : ∀ j, h.val j (Sum.inl 0) = (e0 k K) j := by
      intro j; rw [← h0]; simp [Matrix.mulVec_single_one, e0]
    have cf : ∀ j, h.val j (Sum.inr 0) = (f0 k) j := by
      intro j; rw [← hf]; simp [Matrix.mulVec_single_one, f0]
    simp only [Matrix.mulVec, dotProduct]
    rw [← (sig k).symm.sum_comp]
    simp only [Fintype.sum_sum_type, sig_symm_inl, sig_symm_e0, sig_symm_f0, Fintype.sum_unique,
      Finset.univ_unique]
    have n1 : Sum.map Fin.succ Fin.succ a ≠ (Sum.inl 0 : Fin (k + 1) ⊕ Fin (k + 1)) := by
      rcases a with a | a <;> simp [Fin.succ_ne_zero]
    have n2 : Sum.map Fin.succ Fin.succ a ≠ (Sum.inr 0 : Fin (k + 1) ⊕ Fin (k + 1)) := by
      rcases a with a | a <;> simp [Fin.succ_ne_zero]
    simp [sig_symm_e0, sig_symm_f0, c0, cf, e0, f0, eps, Pi.single_apply, n1, n2]
  · rw [liM_mulVec_e0]; exact (fix_coords hh h0 hf x).1
  · rw [liM_mulVec_f0]; exact (fix_coords hh h0 hf x).2

theorem levi_surj (g : StatedSp (k + 1) K) (h0 : vact k g (e0 k K) = e0 k K)
    (hf : vact k g (f0 k) = f0 k) :
    ∃ A ∈ TauCeti.GLSymplectic (Fin k) K, liG A = (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K) := by
  have hg : (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K) ∈ isoSp (k + 1) K := by
    rw [← statedSp_eq]; exact g.2
  have hgi : ((g⁻¹ : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K) ∈ isoSp (k + 1) K := by
    rw [← statedSp_eq]; exact (g⁻¹).2
  have hinv : ∀ v, vact k g v = v → vact k g⁻¹ v = v := by
    intro v hv
    unfold vact at *
    have : ((g⁻¹ : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ v =
        ((g⁻¹ : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ
          ((g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *ᵥ v) := by rw [hv]
    rw [this, Matrix.mulVec_mulVec]
    have h1 : ((g⁻¹ : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val *
        (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = 1 := by
      rw [← Units.val_mul]; simp
    rw [h1, Matrix.one_mulVec]
  set Am : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K :=
    Matrix.of fun a b => (g : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val (eps k a) (eps k b) with hAm
  set Am' : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) K :=
    Matrix.of fun a b => ((g⁻¹ : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val (eps k a) (eps k b)
    with hAm'
  have e1 := eq_liM hg h0 hf
  have e2 := eq_liM hgi (hinv _ h0) (hinv _ hf)
  rw [← hAm] at e1
  rw [← hAm'] at e2
  have m1 : Am * Am' = 1 := by
    apply liM_injective
    rw [liM_mul, liM_one, ← e1, ← e2, ← Units.val_mul]; simp
  have m2 : Am' * Am = 1 := by
    apply liM_injective
    rw [liM_mul, liM_one, ← e1, ← e2, ← Units.val_mul]; simp
  let A : GL (Fin k ⊕ Fin k) K := ⟨Am, Am', m1, m2⟩
  have hAiso : A ∈ isoSp k K := by
    intro x y
    have := hg (extv x) (extv y)
    rw [e1, B_split (liM Am *ᵥ extv x), B_split (extv x)] at this
    have h' : ∀ z : Fin k ⊕ Fin k → K, (extv z) ∘ eps k = z := by
      intro z; funext a; exact extv_eps z a
    have h : ∀ z : Fin k ⊕ Fin k → K, (liM Am *ᵥ extv z) ∘ eps k = Am *ᵥ z := by
      intro z; funext a; rw [Function.comp_apply, liM_mulVec_eps, h']
    rw [h x, h y, h', h', liM_mulVec_e0, liM_mulVec_e0, liM_mulVec_f0, liM_mulVec_f0,
      (extv_isW x).1, (extv_isW x).2, (extv_isW y).1, (extv_isW y).2] at this
    simpa using this
  refine ⟨A, isoSp_le_glsp hAiso, ?_⟩
  apply Units.ext
  exact e1.symm

/-! ### `E` moves `f₀` -/

theorem isW_negG {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) : IsW k (-u) :=
  ⟨by simp [hu.1], by simp [hu.2]⟩

theorem B_self_neg {u : Fin (k + 1) ⊕ Fin (k + 1) → K} : B u (-u) = 0 := by
  rw [show -u = (-1 : K) • u by simp, B_smul_right, B_self, mul_zero]

theorem B_neg_self {u : Fin (k + 1) ⊕ Fin (k + 1) → K} : B (-u) u = 0 := by
  rw [show -u = (-1 : K) • u by simp, B_smul_left, B_self, mul_zero]

/-- `τ(u,c)` as an element of `Sp`. -/
@[expose] def tauG (u : Fin (k + 1) ⊕ Fin (k + 1) → K) (hu : IsW k u) (c : K) : StatedSp (k + 1) K :=
  ⟨⟨tauMat k u c, tauMat k (-u) (-c), by
    rw [tauMat_mul k hu (isW_negG hu), B_neg_self]; simp [tauMat_zero k],
    by rw [tauMat_mul k (isW_negG hu) hu, B_self_neg]; simp [tauMat_zero k]⟩,
   by rw [statedSp_eq]; exact fun x y => tauMat_isometry k hu c x y⟩

theorem tauG_val (u : Fin (k + 1) ⊕ Fin (k + 1) → K) (hu : IsW k u) (c : K) :
    ((tauG u hu c : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val = tauMat k u c := rfl

theorem tauG_mem_P1g (u : Fin (k + 1) ⊕ Fin (k + 1) → K) (hu : IsW k u) (c : K) :
    tauG u hu c ∈ P1g k K := by
  show vact k _ _ = _
  unfold vact
  rw [tauG_val, tauMat_mulVec k, B_self, B_e0_Wg k hu]
  simp

theorem tauG_mem_Eg (u : Fin (k + 1) ⊕ Fin (k + 1) → K) (hu : IsW k u) (c : K) :
    tauG u hu c ∈ Eg k K := ⟨u, c, hu, rfl⟩

theorem exists_E_fix_f0 (g : ↥(P1g k K)) :
    ∃ τ ∈ E' k K, vact k ((τ * g : ↥(P1g k K)) : StatedSp (k + 1) K) (f0 k) = f0 k := by
  have hg : ((g : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K) ∈ isoSp (k + 1) K := by
    rw [← statedSp_eq]; exact (g : StatedSp (k + 1) K).2
  have hge : vact k (g : StatedSp (k + 1) K) (e0 k K) = e0 k K := g.2
  set f := vact k (g : StatedSp (k + 1) K) (f0 k) with hfdef
  have hB1 : B (e0 k K) f = 1 := by
    have := hg (e0 k K) (f0 k)
    have h' : B (e0 k K) (f0 k) = (1 : K) := by
      rw [B_e0_left]; simp [f0]
    unfold vact at hge hfdef
    rw [hge, ← hfdef, h'] at this
    exact this
  rw [B_e0_left] at hB1
  set α := f (Sum.inl 0) with hα
  set u : Fin (k + 1) ⊕ Fin (k + 1) → K := f - f0 k - α • e0 k K with hu
  have huW : IsW k u := by
    constructor
    · simp [hu, f0, e0, hα]
    · simp [hu, f0, e0, hB1]
  have hfu : f = f0 k + α • e0 k K + u := by rw [hu]; abel
  have hBfu : B f u = 0 := by
    rw [hfu, B_add_left, B_add_left, B_smul_left, B_self, B_e0_Wg k huW]
    have : B (f0 k) u = 0 := by
      rw [B_skew]
      have : B u (f0 k) = u (Sum.inl 0) := B_single_inr u 0
      rw [this, huW.1]; simp
    rw [this]; simp
  have hBfe : B f (e0 k K) = -1 := by rw [B_e0_right, hB1]
  refine ⟨⟨tauG u huW α, tauG_mem_P1g u huW α⟩, ?_, ?_⟩
  · show tauG u huW α ∈ Eg k K
    exact tauG_mem_Eg u huW α
  · show vact k (tauG u huW α * (g : StatedSp (k + 1) K)) (f0 k) = f0 k
    have : vact k (tauG u huW α * (g : StatedSp (k + 1) K)) (f0 k) =
        tauMat k u α *ᵥ f := by
      unfold vact
      rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
      rfl
    rw [this, tauMat_mulVec k, hBfu, hBfe, hfu]
    module

/-- `P₁` is generated by `E` and the transvections `t_{w,a}`, `w ∈ W`. -/
theorem P1g_gen' [Finite K] (h2 : (2 : K) ≠ 0) (H : Subgroup ↥(P1g k K)) (hE : E' k K ≤ H)
    (hT : ∀ (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (hw : IsW k w) (a : K),
      (⟨tvLift k w a, tvLift_mem_P1g k hw a⟩ : ↥(P1g k K)) ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨τ, hτ, hτf⟩ := exists_E_fix_f0 g
  set g' : ↥(P1g k K) := τ * g with hg'
  have hg'e : vact k (g' : StatedSp (k + 1) K) (e0 k K) = e0 k K := g'.2
  obtain ⟨A, hA, hAg⟩ := levi_surj (g' : StatedSp (k + 1) K) hg'e hτf
  let Hg : Subgroup (GL (Fin (k + 1) ⊕ Fin (k + 1)) K) :=
    (H.map (P1g k K).subtype).map (StatedSp (k + 1) K).subtype
  have hmem := levi_gen Hg (fun w hw a => ⟨_, ⟨_, hT w hw a, rfl⟩, rfl⟩) A hA
  rw [hAg] at hmem
  obtain ⟨h1, ⟨h, hh, rfl⟩, h1eq⟩ := hmem
  have : h = g' := Subtype.ext (Subtype.ext h1eq)
  have hg'H : g' ∈ H := this ▸ hh
  have : g = τ⁻¹ * g' := by rw [hg']; group
  rw [this]
  exact H.mul_mem (H.inv_mem (hE hτ)) hg'H

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
