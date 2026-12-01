module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Swap

/-!
# Small Levi lemma, reduced calculus (node `qs-o-smalllevi`)

Elements of `Ω` acting only on the coordinates `(x_{j₀}, V₀, y_{j₀})` are described by their
action on the reduced triple `(ξ, z, η) = (x_{j₀}, z, y_{j₀})`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Reduced triples. -/
abbrev oslvRed (K : Type) (κ : Type) := K × (κ → K) × K

/-- Polar form on `V₀`. -/
@[expose] def oslvB (M₀ : Matrix κ κ K) (n z : κ → K) : K := n ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ z)
/-- Quadratic form on `V₀`. -/
@[expose] def oslvQ (M₀ : Matrix κ κ K) (n : κ → K) : K := n ⬝ᵥ (M₀ *ᵥ n)

/-- Reduced coordinates of a vector. -/
@[expose] def oslvRd (j₀ : Fin m) (v : OI m κ → K) : oslvRed K κ := (vx v j₀, vz v, vy v j₀)

/-- Lift of a map of reduced triples. -/
@[expose] def oslvLift (j₀ : Fin m) (F : oslvRed K κ → oslvRed K κ) (v : OI m κ → K) :
    OI m κ → K :=
  omp_ins (vx v + Pi.single j₀ ((F (oslvRd j₀ v)).1 - vx v j₀)) (F (oslvRd j₀ v)).2.1
    (vy v + Pi.single j₀ ((F (oslvRd j₀ v)).2.2 - vy v j₀))

theorem oslvLift_vx (j₀ : Fin m) (F : oslvRed K κ → oslvRed K κ) (v : OI m κ → K) :
    vx (oslvLift j₀ F v) = vx v + Pi.single j₀ ((F (oslvRd j₀ v)).1 - vx v j₀) := rfl
theorem oslvLift_vz (j₀ : Fin m) (F : oslvRed K κ → oslvRed K κ) (v : OI m κ → K) :
    vz (oslvLift j₀ F v) = (F (oslvRd j₀ v)).2.1 := rfl
theorem oslvLift_vy (j₀ : Fin m) (F : oslvRed K κ → oslvRed K κ) (v : OI m κ → K) :
    vy (oslvLift j₀ F v) = vy v + Pi.single j₀ ((F (oslvRd j₀ v)).2.2 - vy v j₀) := rfl

theorem oslvRd_lift (j₀ : Fin m) (F : oslvRed K κ → oslvRed K κ) (v : OI m κ → K) :
    oslvRd j₀ (oslvLift j₀ F v) = F (oslvRd j₀ v) := by
  simp only [oslvRd, oslvLift_vx, oslvLift_vz, oslvLift_vy, Pi.add_apply, Pi.single_eq_same]
  ext <;> simp

theorem oslvLift_lift (j₀ : Fin m) (F G : oslvRed K κ → oslvRed K κ) (v : OI m κ → K) :
    oslvLift j₀ F (oslvLift j₀ G v) = oslvLift j₀ (F ∘ G) v := by
  refine omp_ext ?_ ?_ ?_
  · rw [oslvLift_vx, oslvLift_vx, oslvRd_lift, oslvLift_vx]
    funext i
    by_cases hi : i = j₀
    · subst hi; simp [oslvRd_lift, Function.comp]
    · simp [Function.comp, Pi.single_apply, hi]
  · rw [oslvLift_vz, oslvLift_vz, oslvRd_lift]; rfl
  · rw [oslvLift_vy, oslvLift_vy, oslvRd_lift, oslvLift_vy]
    funext i
    by_cases hi : i = j₀
    · subst hi; simp [oslvRd_lift, Function.comp]
    · simp [Function.comp, Pi.single_apply, hi]

theorem oslvLift_id (j₀ : Fin m) (v : OI m κ → K) : oslvLift j₀ id v = v := by
  refine omp_ext ?_ ?_ ?_
  · funext i; simp [oslvLift_vx, oslvRd]
  · rfl
  · funext i; simp [oslvLift_vy, oslvRd]

/-- The reduced map of the root element `x(n)` of `R⁺` (index `j₀`, vector `n ∈ V₀`). -/
@[expose] def oslvXr (M₀ : Matrix κ κ K) (n : κ → K) : oslvRed K κ → oslvRed K κ :=
  fun r => (r.1 - oslvB M₀ n r.2.1 - oslvQ M₀ n * r.2.2, r.2.1 + r.2.2 • n, r.2.2)

/-- The reduced map of the root element `y(n)` of `R⁻`. -/
@[expose] def oslvYr (M₀ : Matrix κ κ K) (n : κ → K) : oslvRed K κ → oslvRed K κ :=
  fun r => (r.1, r.2.1 + r.1 • n, r.2.2 - oslvB M₀ n r.2.1 - oslvQ M₀ n * r.1)

/-- The reduced map of a Levi element. -/
@[expose] def oslvLev (δ : K) (H : Matrix κ κ K) : oslvRed K κ → oslvRed K κ :=
  fun r => (δ * r.1, H *ᵥ r.2.1, δ⁻¹ * r.2.2)

/-- Swap of the outer coordinates of a reduced triple. -/
@[expose] def oslvSw : oslvRed K κ → oslvRed K κ := fun r => (r.2.2, r.2.1, r.1)

theorem oslvYr_eq (M₀ : Matrix κ κ K) (n : κ → K) :
    oslvYr M₀ n = oslvSw ∘ oslvXr M₀ n ∘ oslvSw := by
  funext r; simp [oslvYr, oslvXr, oslvSw, Function.comp]

section
variable (M₀ : Matrix κ κ K) (j₀ : Fin m) (n : κ → K)

theorem oslv_X_aux1 (y : Fin m → K) :
    ((Matrix.of fun k j => if j = j₀ then n k else 0 : Matrix κ (Fin m) K) *ᵥ y) = y j₀ • n := by
  funext k
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem oslv_X_aux2 (c : K) (y : Fin m → K) :
    ((Matrix.of fun i j => if i = j₀ ∧ j = j₀ then c else 0 : Matrix (Fin m) (Fin m) K) *ᵥ y) =
      Pi.single j₀ (c * y j₀) := by
  funext i
  by_cases hi : i = j₀
  · subst hi; simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct, hi, Pi.single_apply]

theorem oslv_X_aux3 (z : κ → K) :
    (-((Matrix.of fun k j => if j = j₀ then n k else 0 : Matrix κ (Fin m) K)ᵀ * (M₀ + M₀ᵀ))) *ᵥ z =
      Pi.single j₀ (-oslvB M₀ n z) := by
  funext i
  by_cases hi : i = j₀
  · subst hi
    simp [Matrix.mulVec, dotProduct, oslvB, Matrix.mul_apply, Matrix.neg_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · simp [Matrix.mulVec, dotProduct, hi, Pi.single_apply, Matrix.mul_apply]

theorem oslv_exists_X : ∃ u ∈ Rp m M₀, ∀ v, (u : Matrix (OI m κ) (OI m κ) K) *ᵥ v =
    oslvLift j₀ (oslvXr M₀ n) v := by
  set N : Matrix κ (Fin m) K := Matrix.of fun k j => if j = j₀ then n k else 0 with hN
  set T : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j => if i = j₀ ∧ j = j₀ then -oslvQ M₀ n else 0 with hT
  have hTy : ∀ y, (T *ᵥ y) ⬝ᵥ y + (N *ᵥ y) ⬝ᵥ (M₀ *ᵥ (N *ᵥ y)) = 0 := by
    intro y
    rw [hT, oslv_X_aux2, hN, oslv_X_aux1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp [oslvQ]
    ring
  obtain ⟨u, hu, hu'⟩ := omp_u_mem M₀ T N hTy
  refine ⟨u, hu, fun v => ?_⟩
  rw [hu', omp_u_mulVec]
  refine omp_ext ?_ ?_ ?_
  · rw [oslvLift_vx]
    simp only [omp_vx_ins]
    rw [hN, oslv_X_aux3, hT, oslv_X_aux2]
    funext i
    by_cases hi : i = j₀
    · subst hi; simp [oslvXr, oslvRd, Pi.single_apply]; ring
    · simp [Pi.single_apply, hi]
  · rw [oslvLift_vz]
    simp only [omp_vz_ins]
    rw [hN, oslv_X_aux1]
    simp [oslvXr, oslvRd]
  · rw [oslvLift_vy]
    simp [oslvRd, oslvXr]

end

theorem oslv_wMat_mulVec (v : OI m κ → K) :
    wMat m κ K *ᵥ v = omp_ins (vy v) (vz v) (vx v) := by
  rw [wMat_mulVec]
  funext r
  rcases r with (i | k) | j <;> rfl

theorem oslv_wG_lift (j₀ : Fin m) (F : oslvRed K κ → oslvRed K κ) (v : OI m κ → K) :
    wMat m κ K *ᵥ oslvLift j₀ F (wMat m κ K *ᵥ v) = oslvLift j₀ (oslvSw ∘ F ∘ oslvSw) v := by
  rw [oslv_wMat_mulVec, oslv_wMat_mulVec]
  have key : ∀ w : OI m κ → K, oslvRd j₀ (omp_ins (vy w) (vz w) (vx w)) = oslvSw (oslvRd j₀ w) :=
    fun w => rfl
  refine omp_ext ?_ ?_ ?_
  · simp only [omp_vx_ins, oslvLift_vy, oslvLift_vx, key, oslvRd, Function.comp]
    rfl
  · simp only [omp_vz_ins, oslvLift_vz, key, oslvRd, Function.comp]
    rfl
  · simp only [omp_vy_ins, oslvLift_vy, oslvLift_vx, key, oslvRd, Function.comp]
    rfl

theorem oslv_exists_Y (M₀ : Matrix κ κ K) (j₀ : Fin m) (n : κ → K) :
    ∃ u ∈ Rm m M₀, ∀ v, (u : Matrix (OI m κ) (OI m κ) K) *ᵥ v = oslvLift j₀ (oslvYr M₀ n) v := by
  obtain ⟨u, hu, hu'⟩ := oslv_exists_X M₀ j₀ n
  refine ⟨wG m κ K * u * (wG m κ K)⁻¹, wG_conj_Rp M₀ hu, fun v => ?_⟩
  rw [wG_inv, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change wMat m κ K *ᵥ ((u : Matrix (OI m κ) (OI m κ) K) *ᵥ (wMat m κ K *ᵥ v)) = _
  rw [hu', oslv_wG_lift, oslvYr_eq]

theorem oslv_gl_ext {g h : GL (OI m κ) K}
    (H : ∀ v, (g : Matrix (OI m κ) (OI m κ) K) *ᵥ v = (h : Matrix (OI m κ) (OI m κ) K) *ᵥ v) :
    g = h := by
  apply Units.ext
  ext i j
  have := congrFun (H (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- A Levi element which acts as `oslvLev δ H` on the reduced triple is a product of five radical
elements as soon as the reduced identity holds. -/
theorem oslv_five (M₀ : Matrix κ κ K) (j₀ : Fin m) {L : GL (OI m κ) K} (δ : K) (H : Matrix κ κ K)
    (hL : ∀ v, (L : Matrix (OI m κ) (OI m κ) K) *ᵥ v = oslvLift j₀ (oslvLev δ H) v)
    (n₁ n₂ n₃ n₄ n₅ : κ → K)
    (hid : oslvXr M₀ n₁ ∘ oslvYr M₀ n₂ ∘ oslvXr M₀ n₃ ∘ oslvYr M₀ n₄ ∘ oslvXr M₀ n₅ =
      oslvLev δ H) :
    ∃ u₁ ∈ Rp m M₀, ∃ u₂ ∈ Rm m M₀, ∃ u₃ ∈ Rp m M₀, ∃ u₄ ∈ Rm m M₀, ∃ u₅ ∈ Rp m M₀,
      L = u₁ * u₂ * u₃ * u₄ * u₅ := by
  obtain ⟨u₁, h₁, e₁⟩ := oslv_exists_X M₀ j₀ n₁
  obtain ⟨u₂, h₂, e₂⟩ := oslv_exists_Y M₀ j₀ n₂
  obtain ⟨u₃, h₃, e₃⟩ := oslv_exists_X M₀ j₀ n₃
  obtain ⟨u₄, h₄, e₄⟩ := oslv_exists_Y M₀ j₀ n₄
  obtain ⟨u₅, h₅, e₅⟩ := oslv_exists_X M₀ j₀ n₅
  refine ⟨u₁, h₁, u₂, h₂, u₃, h₃, u₄, h₄, u₅, h₅, oslv_gl_ext fun v => ?_⟩
  simp only [Units.val_mul, ← Matrix.mulVec_mulVec]
  rw [e₅, e₄, e₃, e₂, e₁, hL]
  simp only [oslvLift_lift]
  rw [← hid]

end NikolovSegal.Quasisimple.LargeField.O
