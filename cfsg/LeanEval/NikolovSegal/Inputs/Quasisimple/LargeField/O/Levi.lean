module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.Swap
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.A.Assembly
public import CFSG.Adapters.SpecialLinearPerfect

/-!
# The Levi `d(SL_m)` (node `om_lf_levi`)

`dL a = diag(a, 1, a⁻ᵀ)`; `dSL : SL_m →* GL (OI m κ)`.  Its image lies in `OG`, and in `OmG` for `m
≥ 3`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `diag(a, 1_κ, a⁻ᵀ)`. -/
@[expose] def dL (a : GL (Fin m) K) : GL (OI m κ) K where
  val := Matrix.fromBlocks (Matrix.fromBlocks (a : Matrix (Fin m) (Fin m) K) 0 0 1) 0 0
    (((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ)
  inv := Matrix.fromBlocks (Matrix.fromBlocks ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) 0 0
      1) 0 0
    ((a : Matrix (Fin m) (Fin m) K)ᵀ)
  val_inv := by
    have h1 : (a : Matrix (Fin m) (Fin m) K) * ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        1 := by
      rw [← Units.val_mul]; simp
    have h2 : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ * (a : Matrix (Fin m) (Fin m) K)ᵀ =
        1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      h1, h2, Matrix.mul_one, Matrix.fromBlocks_one]
  inv_val := by
    have h1 : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (a : Matrix (Fin m) (Fin m) K) =
        1 := by
      rw [← Units.val_mul]; simp
    have h2 : (a : Matrix (Fin m) (Fin m) K)ᵀ * ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ =
        1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      h1, h2, Matrix.mul_one, Matrix.fromBlocks_one]

theorem dL_mul (a b : GL (Fin m) K) : (dL (κ := κ) (a * b)) = dL a * dL b := by
  apply Units.ext
  simp only [dL, Units.val_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.mul_one, Units.val_mul, _root_.mul_inv_rev, Matrix.transpose_mul]

theorem dL_one : (dL (κ := κ) (1 : GL (Fin m) K)) = 1 := by
  apply Units.ext
  simp [dL, Matrix.fromBlocks_one]

theorem dL_mulVec (a : GL (Fin m) K) (v : OI m κ → K) :
    ((dL a : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ v =
        omp_ins ((a : Matrix (Fin m) (Fin m) K) *ᵥ vx v) (vz v)
      ((((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) *ᵥ vy v) := by
  funext r
  rcases r with (i | k) | j
  · simp [dL, omp_ins, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vx, vz, vy,
      Matrix.fromBlocks]
  · simp [dL, omp_ins, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vx, vz, vy,
      Matrix.fromBlocks,
      Matrix.one_apply]
  · simp [dL, omp_ins, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, vx, vz, vy,
      Matrix.fromBlocks]

theorem dL_mem_OG (M₀ : Matrix κ κ K) (a : GL (Fin m) K) : dL a ∈ OG m M₀ := by
  intro v
  change Qf M₀ (((dL a : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ v) = Qf M₀ v
  rw [dL_mulVec, om_Qf_ins]
  have h : ((a : Matrix (Fin m) (Fin m) K) *ᵥ vx v) ⬝ᵥ
      ((((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ) *ᵥ vy v) = vx v ⬝ᵥ vy v := by
    have e1 : ∀ (A : Matrix (Fin m) (Fin m) K) (x z : Fin m → K), (A *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (Aᵀ *ᵥ z) :=
        by
      intro A x z
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [e1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    have h1 : ((a⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * (a : Matrix (Fin m) (Fin m) K) =
        1 := by
      rw [← Units.val_mul]; simp
    rw [h1, Matrix.transpose_one, Matrix.one_mulVec]
  simp only [Qf]
  rw [h]

/-- The Levi  inside . -/
@[expose] def dSL (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (K : Type) [Field K] :
    Matrix.SpecialLinearGroup (Fin m) K →* GL (OI m κ) K where
  toFun a := dL (Matrix.SpecialLinearGroup.toGL a)
  map_one' := by simp [dL_one]
  map_mul' a b := by simp [dL_mul]

theorem dSL_mem_OG (M₀ : Matrix κ κ K) (a : Matrix.SpecialLinearGroup (Fin m) K) :
    dSL m κ K a ∈ OG m M₀ := dL_mem_OG M₀ _

theorem dSL_mem_OmG (M₀ : Matrix κ κ K) (hm : 3 ≤ m) (a : Matrix.SpecialLinearGroup (Fin m) K) :
    dSL m κ K a ∈ OmG m M₀ := by
  have htop : commutator (Matrix.SpecialLinearGroup (Fin m) K) = ⊤ :=
    CFSG.ClassicalModels.specialLinear_commutator_eq_top_of_three_le hm
  have ha : a ∈ commutator (Matrix.SpecialLinearGroup (Fin m) K) := by rw [htop]; trivial
  have h1 : (commutator (Matrix.SpecialLinearGroup (Fin m) K)).map (dSL m κ K) ≤ OmG m M₀ := by
    rw [commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono (fun x ⟨y, _, hy⟩ => hy ▸ dSL_mem_OG M₀ y)
      (fun x ⟨y, _, hy⟩ => hy ▸ dSL_mem_OG M₀ y)
  exact h1 ⟨a, ha, rfl⟩

/-- Entrywise field automorphism on `GL (Fin m)`. -/
@[expose] def omMapF (σ : K ≃+* K) : GL (Fin m) K ≃* GL (Fin m) K :=
  Units.mapEquiv (σ.mapMatrix (m := Fin m)).toMulEquiv

theorem coe_omMapF (σ : K ≃+* K) (g : GL (Fin m) K) :
    ((omMapF σ g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        (g : Matrix (Fin m) (Fin m) K).map σ := rfl

theorem omTw_dL (a b : Fin m → Kˣ) (H : GL κ K) (σ : K ≃+* K) (ν : Kˣ)
    (hab : ∀ j, b j = ν * (a j)⁻¹) (g : GL (Fin m) K) :
    omTw (levGL a b H) σ (dL g) =
      dL (A.diagGL a * omMapF σ g * (A.diagGL a)⁻¹ : GL (Fin m) K) := by
  apply Units.ext
  have hD : ((A.diagGL a : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      Matrix.diagonal fun i => (a i : K) := rfl
  have hDi : (((A.diagGL a)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K) := rfl
  have hH : (H : Matrix κ κ K) * ((H⁻¹ : GL κ K) : Matrix κ κ K) = 1 := by
    rw [← Units.val_mul]; simp
  have hbd : Matrix.diagonal (fun i => (b i : K)) = Matrix.diagonal (fun i => (ν : K)) *
      Matrix.diagonal fun i => (((a i)⁻¹ : Kˣ) : K) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; rw [hab i]; simp
  simp only [omTw, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, coe_omMap]
  rw [levGL_inv_val]
  have hz : ∀ {p q : Type} [Fintype p] [Fintype q], (0 : Matrix p q K).map σ = 0 :=
    fun {p q} _ _ => Matrix.map_zero _ (map_zero σ)
  have ho : ∀ {p : Type} [Fintype p] [DecidableEq p], (1 : Matrix p p K).map σ = 1 :=
    fun {p} _ _ => Matrix.map_one _ (map_zero σ) (map_one σ)
  simp only [levGL_val, dL, Matrix.fromBlocks_map, hz, ho,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hH,
    Matrix.mul_one, Matrix.one_mul]
  have hinv : ((A.diagGL a * omMapF σ g * (A.diagGL a)⁻¹)⁻¹ : GL (Fin m) K) =
      A.diagGL a * (omMapF σ g)⁻¹ * (A.diagGL a)⁻¹ := by group
  rw [hinv]
  congr 1
  ext i j
  simp only [Units.val_mul, hD, hDi, map_inv, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.map_apply, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, hab]
  rw [← map_inv, coe_omMapF]
  simp only [Matrix.map_apply, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
  field_simp

theorem toGL_slStd0 (δ : Kˣ) (σ : K ≃+* K) (a : Matrix.SpecialLinearGroup (Fin m) K) :
    Matrix.SpecialLinearGroup.toGL (A.slStd m K δ σ 0 a) =
      A.diagGL (stdA δ) * omMapF σ (Matrix.SpecialLinearGroup.toGL a) * (A.diagGL (stdA δ))⁻¹ := by
  have h1 : A.slStd m K δ σ 0 =
      CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation
      m K (A.diag1 m K δ) * A.slFld σ := by
    simp [A.slStd]
  rw [h1]
  change Matrix.SpecialLinearGroup.toGL
    (CFSG.ComponentClassification.CatalogueBHigherLinearAction.slConjugation m K (A.diag1 m K δ)
      (A.slFld σ a)) = _
  rw [CFSG.ComponentClassification.CatalogueBHigherLinearAction.toGL_slConjugation]
  have h2 : A.diag1 m K δ = A.diagGL (stdA δ) := rfl
  rw [h2]
  congr 2
  apply Units.ext
  ext i j
  exact A.slFld_apply σ a i j

/-- Pushing the twisted commutators of `SL_m` (core) into `GL (OI m κ)`. -/
theorem om_coverLevi : ∃ K₀ L : ℕ, ∀ (m : ℕ), 3 ≤ m → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
    ∀ (σ : Fin L → (K ≃+* K)) (δ ν : Fin L → Kˣ) (H : Fin L → GL κ K),
    ∃ c : Fin L → Matrix.SpecialLinearGroup (Fin m) K, ∀ a : Matrix.SpecialLinearGroup (Fin m) K,
      ∃ x : Fin L → Matrix.SpecialLinearGroup (Fin m) K,
        dSL m κ K a = prodFin fun i => (dSL m κ K (x i))⁻¹ *
          omTw (dSL m κ K (c i) * stdLev (m :=
              m) (1 : Kˣ) 1 (δ i) (ν i) (H i)) (σ i) (dSL m κ K (x i)) := by
  obtain ⟨K₀, L, h⟩ := A.sl_core
  refine ⟨K₀, L, fun m hm κ _ _ K _ _ hK σ δ ν H => ?_⟩
  obtain ⟨c, hc⟩ := h m hm K hK δ σ (fun _ => 0) (fun _ => Nat.zero_le _)
  refine ⟨c, fun a => ?_⟩
  obtain ⟨x, hx⟩ := hc a
  refine ⟨x, ?_⟩
  have hterm : ∀ i, dSL m κ K (twComm (MulAut.conj (c i) * A.slStd m K (δ i) (σ i) 0) (x i)) =
      (dSL m κ K (x i))⁻¹ * omTw (dSL m κ K (c i) * stdLev (m :=
          m) (1 : Kˣ) 1 (δ i) (ν i) (H i)) (σ i)
        (dSL m κ K (x i)) := by
    intro i
    have hstd : stdLev (m := m) (κ := κ) (1 : Kˣ) 1 (δ i) (ν i) (H i) =
        levGL (stdA (δ i)) (fun j => ν i * (stdA (δ i) j)⁻¹) (H i) := by
      unfold stdLev
      congr 1
      · funext j; simp
      · funext j; simp
    have hS : dSL m κ K (A.slStd m K (δ i) (σ i) 0 (x i)) =
        omTw (levGL (stdA (δ i)) (fun j => ν i * (stdA (δ i) j)⁻¹) (H i)) (σ i) (dSL m κ K (x i)) :=
            by
      show dL (Matrix.SpecialLinearGroup.toGL (A.slStd m K (δ i) (σ i) 0 (x i))) =
        omTw (levGL (stdA (δ i)) (fun j => ν i * (stdA (δ i) j)⁻¹) (H i)) (σ i)
          (dL (Matrix.SpecialLinearGroup.toGL (x i)))
      rw [omTw_dL _ _ _ _ (ν i) (fun j => rfl), toGL_slStd0]
    simp only [twComm, map_mul, map_inv, MulAut.mul_apply, MulAut.conj_apply, hS, omTw,
      MonoidHom.coe_mk, OneHom.coe_mk, _root_.mul_inv_rev, hstd, mul_assoc]
  conv_lhs => rw [hx]
  simp only [prodFin, map_list_prod, List.map_ofFn]
  congr 1
  congr 1
  funext j
  exact hterm j

end NikolovSegal.Quasisimple.LargeField.O
