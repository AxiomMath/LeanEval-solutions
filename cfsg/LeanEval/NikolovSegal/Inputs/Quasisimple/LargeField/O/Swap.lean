module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.O.RadCover

/-!
# The swap isometry `w : X ↔ Y` (node `om_lf_swap`)

`wG` is the permutation matrix of `sw : OI → OI`.  It lies in `OG`, is an involution, conjugates
`Rp` to `Rm` and `levGL a b H` to `levGL b a H`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Swap `X ↔ Y`, fixing `V₀`. -/
@[expose] def sw : OI m κ → OI m κ
  | .inl (.inl i) => .inr i
  | .inl (.inr k) => .inl (.inr k)
  | .inr j => .inl (.inl j)

theorem sw_sw (i : OI m κ) : sw (sw i) = i := by
  rcases i with (i | k) | j <;> rfl

theorem sw_inj : Function.Injective (sw : OI m κ → OI m κ) := fun a b h => by
  rw [← sw_sw a, h, sw_sw]

theorem rk_sw (i : OI m κ) : rk (sw i) = rkd i := by
  rcases i with (i | k) | j <;> simp [sw, rk, rkd]

/-- The permutation matrix of `sw`. -/
@[expose] def wMat (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (K : Type) [Field K] :
    Matrix (OI m κ) (OI m κ) K := Matrix.of fun i j => if i = sw j then 1 else 0

theorem wMat_mul_self : (wMat m κ K) * wMat m κ K = 1 := by
  ext i j
  simp only [wMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (sw i)]
  · simp [sw_sw, sw_inj.eq_iff]
  · intro k _ hk
    have : ¬ (i = sw k) := fun hh => hk (by rw [hh, sw_sw])
    simp [this]
  · simp

/-- The swap element of `GL`. -/
@[expose] def wG (m : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] (K : Type) [Field K] :
    GL (OI m κ) K := ⟨wMat m κ K, wMat m κ K, wMat_mul_self, wMat_mul_self⟩

theorem wG_inv : (wG m κ K)⁻¹ = wG m κ K := by
  rw [inv_eq_iff_mul_eq_one]
  exact Units.ext wMat_mul_self

theorem wMat_mul_apply (A : Matrix (OI m κ) (OI m κ) K) (i j : OI m κ) :
    (wMat m κ K * A) i j = A (sw i) j := by
  simp only [wMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (sw i)]
  · simp [sw_sw]
  · intro k _ hk
    have : ¬ (i = sw k) := fun hh => hk (by rw [hh, sw_sw])
    simp [this]
  · simp

theorem mul_wMat_apply (A : Matrix (OI m κ) (OI m κ) K) (i j : OI m κ) :
    (A * wMat m κ K) i j = A i (sw j) := by
  simp only [wMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (sw j)]
  · simp [sw_sw]
  · intro k _ hk
    have : ¬ (k = sw j) := hk
    simp [this]
  · simp

theorem wG_conj_apply (A : Matrix (OI m κ) (OI m κ) K) (i j : OI m κ) :
    (wMat m κ K * A * wMat m κ K) i j = A (sw i) (sw j) := by
  rw [mul_wMat_apply, wMat_mul_apply]

theorem wMat_mulVec (v : OI m κ → K) : wMat m κ K *ᵥ v = fun i => v (sw i) := by
  funext i
  simp only [wMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (sw i)]
  · simp [sw_sw]
  · intro k _ hk
    have : ¬ (i = sw k) := fun hh => hk (by rw [hh, sw_sw])
    simp [this]
  · simp

theorem wG_mem_OG (M₀ : Matrix κ κ K) : wG m κ K ∈ OG m M₀ := by
  intro v
  change Qf M₀ (wMat m κ K *ᵥ v) = Qf M₀ v
  rw [wMat_mulVec]
  have h1 : vx (fun i => v (sw i) : OI m κ → K) = vy v := rfl
  have h2 : vy (fun i => v (sw i) : OI m κ → K) = vx v := rfl
  have h3 : vz (fun i => v (sw i) : OI m κ → K) = vz v := rfl
  simp only [Qf, h1, h2, h3]
  rw [dotProduct_comm]

theorem wG_conj_val (u : GL (OI m κ) K) (i j : OI m κ) :
    ((wG m κ K * u * (wG m κ K)⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) i j =
      (u : Matrix (OI m κ) (OI m κ) K) (sw i) (sw j) := by
  rw [wG_inv]
  change (wMat m κ K * (u : Matrix (OI m κ) (OI m κ) K) * wMat m κ K) i j = _
  exact wG_conj_apply _ i j

theorem wG_conj_Rp (M₀ : Matrix κ κ K) {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) :
    wG m κ K * u * (wG m κ K)⁻¹ ∈ Rm m M₀ := by
  refine ⟨(OG m M₀).mul_mem ((OG m M₀).mul_mem (wG_mem_OG M₀) hu.1)
    ((OG m M₀).inv_mem (wG_mem_OG M₀)), ?_⟩
  intro i j hij
  rw [wG_conj_val]
  rw [hu.2 _ _ (by rw [rk_sw, rk_sw]; omega)]
  simp [Matrix.one_apply, sw_inj.eq_iff]

theorem wG_conj_Rm (M₀ : Matrix κ κ K) {u : GL (OI m κ) K} (hu : u ∈ Rm m M₀) :
    wG m κ K * u * (wG m κ K)⁻¹ ∈ Rp m M₀ := by
  refine ⟨(OG m M₀).mul_mem ((OG m M₀).mul_mem (wG_mem_OG M₀) hu.1)
    ((OG m M₀).inv_mem (wG_mem_OG M₀)), ?_⟩
  intro i j hij
  rw [wG_conj_val]
  rw [hu.2 _ _ (by
    have h1 : rkd (sw j) = rk j := by rcases j with (j | k) | j <;> simp [sw, rk, rkd]
    have h2 : rkd (sw i) = rk i := by rcases i with (i | k) | i <;> simp [sw, rk, rkd]
    rw [h1, h2]; exact hij)]
  simp [Matrix.one_apply, sw_inj.eq_iff]

theorem wG_conj_lev (a b : Fin m → Kˣ) (H : GL κ K) :
    wG m κ K * levGL a b H * (wG m κ K)⁻¹ = levGL b a H := by
  apply Units.ext
  ext i j
  rw [wG_conj_val]
  rcases i with (i | k) | i <;> rcases j with (j | l) | j <;>
    simp [sw, levGL_val, Matrix.fromBlocks, Matrix.diagonal_apply]

theorem wG_mul_self : wG m κ K * wG m κ K = 1 := Units.ext wMat_mul_self

theorem omMap_wG (σ : K ≃+* K) : omMap σ (wG m κ K) = wG m κ K := by
  apply Units.ext
  ext i j
  change σ (wMat m κ K i j) = wMat m κ K i j
  simp only [wMat, Matrix.of_apply]
  split_ifs <;> simp

theorem omTw_conj_wG (L : GL (OI m κ) K) (σ : K ≃+* K) (x : GL (OI m κ) K) :
    omTw (wG m κ K * L * (wG m κ K)⁻¹) σ (wG m κ K * x * (wG m κ K)⁻¹) =
      wG m κ K * omTw L σ x * (wG m κ K)⁻¹ := by
  simp only [omTw, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_inv, omMap_wG, _root_.mul_inv_rev,
    inv_inv, mul_assoc]
  simp [mul_assoc]

theorem conj_twist_aux {G : Type*} [Group G] (c x Y : G) :
    (c * x * c⁻¹)⁻¹ * (c * Y * c⁻¹) = c * (x⁻¹ * Y) * c⁻¹ := by group

theorem conj_conj_aux {G : Type*} [Group G] (c g : G) (hc : c * c = 1) :
    c * (c * g * c⁻¹) * c⁻¹ = g := by
  have : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  rw [this]
  calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp only [mul_assoc]
    _ = g := by rw [hc]; simp

theorem prodFin_conj {G : Type*} [Group G] (c : G) {S : ℕ} (f : Fin S → G) :
    prodFin (fun i => c * f i * c⁻¹) = c * prodFin f * c⁻¹ := by
  induction S with
  | zero => simp [prodFin]
  | succ S ih =>
    simp only [prodFin, List.ofFn_succ, List.prod_cons] at ih ⊢
    rw [ih (fun i => f i.succ)]
    group

/-- The Levi element for the opposite radical: `w · stdLev · w⁻¹`. -/
@[expose] def stdLevM (κ' ρ δ ν : Kˣ) (H : GL κ K) : GL (OI m κ) K :=
  wG m κ K * stdLev κ' ρ δ ν H * (wG m κ K)⁻¹

/-- **`R⁻` is covered.** -/
theorem om_coverRm (κ : Type) [Fintype κ] [DecidableEq κ] : ∃ K₀ L : ℕ,
    ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (m : ℕ) (M₀ : Matrix κ κ K)
    (σ : Fin L → (K ≃+* K)) (ρ δ ν : Fin L → Kˣ) (H : Fin L → GL κ K),
    (∀ i (κ' : Kˣ) (u : GL (OI m κ) K), u ∈ Rm m M₀ →
      omTw (stdLevM κ' (ρ i) (δ i) (ν i) (H i)) (σ i) u ∈ Rm m M₀) →
    ∃ κs : Fin L → Kˣ, ∀ g ∈ Rm m M₀,
      ∃ x : Fin L → GL (OI m κ) K, (∀ i, x i ∈ Rm m M₀) ∧
        g = prodFin fun i => (x i)⁻¹ * omTw (stdLevM (κs i) (ρ i) (δ i) (ν i) (H i)) (σ i) (x i) :=
            by
  obtain ⟨K₀, L, h⟩ := om_coverRp κ
  refine ⟨K₀, L, fun K _ _ hK m M₀ σ ρ δ ν H hpres => ?_⟩
  have hpres' : ∀ i (κ' : Kˣ) (u : GL (OI m κ) K), u ∈ Rp m M₀ →
      omTw (stdLev κ' (ρ i) (δ i) (ν i) (H i)) (σ i) u ∈ Rp m M₀ := by
    intro i κ' u hu
    have h1 := hpres i κ' _ (wG_conj_Rp M₀ hu)
    have h2 := wG_conj_Rm M₀ h1
    have : omTw (stdLevM κ' (ρ i) (δ i) (ν i) (H i)) (σ i) (wG m κ K * u * (wG m κ K)⁻¹) =
        wG m κ K * omTw (stdLev κ' (ρ i) (δ i) (ν i) (H i)) (σ i) u * (wG m κ K)⁻¹ :=
      omTw_conj_wG _ _ _
    rw [this] at h2
    have h3 := conj_conj_aux (wG m κ K)
      (omTw (stdLev κ' (ρ i) (δ i) (ν i) (H i)) (σ i) u) wG_mul_self
    rw [h3] at h2
    exact h2
  obtain ⟨κs, hcov⟩ := h K hK m M₀ σ ρ δ ν H hpres'
  refine ⟨κs, fun g hg => ?_⟩
  obtain ⟨x', hx'R, hx'⟩ := hcov _ (wG_conj_Rm M₀ hg)
  refine ⟨fun i => wG m κ K * x' i * (wG m κ K)⁻¹, fun i => wG_conj_Rp M₀ (hx'R i), ?_⟩
  have hterm : ∀ i, (wG m κ K * x' i * (wG m κ K)⁻¹)⁻¹ *
      omTw (stdLevM (κs i) (ρ i) (δ i) (ν i) (H i))
      (σ i) (wG m κ K * x' i * (wG m κ K)⁻¹) = wG m κ K * ((x' i)⁻¹ *
        omTw (stdLev (κs i) (ρ i) (δ i) (ν i) (H i)) (σ i) (x' i)) * (wG m κ K)⁻¹ := by
    intro i
    rw [stdLevM, omTw_conj_wG]
    exact conj_twist_aux _ _ _
  simp only [hterm]
  rw [prodFin_conj, ← hx']
  exact (conj_conj_aux _ g wG_mul_self).symm

end NikolovSegal.Quasisimple.LargeField.O
