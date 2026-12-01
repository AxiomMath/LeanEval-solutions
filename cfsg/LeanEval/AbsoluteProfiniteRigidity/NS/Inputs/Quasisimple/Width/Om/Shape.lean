module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Setup
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Parabolic subgroups of the isometry group (node `wOm-shape`)

`P⁺ = Pg` (block upper triangular w.r.t. `X < V₀ < Y`), `Lg` (block diagonal: the Levi factor
`GL(X) × O(V₀)`), `Rp` / `Rm` (block unitriangular upper / lower: the unipotent radicals of `P⁺` / `P⁻`),
`Pm` (block lower triangular).  Everything is a subgroup of `OG m M₀`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix CFSG.Open

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- block rank: `X ↦ 0`, `V₀ ↦ 1`, `Y ↦ 2`. -/
@[expose] def rk : OI m κ → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

/-- reversed block rank: `Y ↦ 0`, `V₀ ↦ 1`, `X ↦ 2`. -/
@[expose] def rkd : OI m κ → ℕ := fun i => 2 - rk i

/-- Block triangular elements of `GL` w.r.t. a block function `b`. -/
@[expose] def btGL (b : OI m κ → ℕ) : Subgroup (GL (OI m κ) K) where
  carrier := {A | (A : Matrix (OI m κ) (OI m κ) K).BlockTriangular b}
  mul_mem' := by
    intro A B hA hB
    show ((A * B : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K).BlockTriangular b
    rw [Units.val_mul]
    exact Matrix.BlockTriangular.mul hA hB
  one_mem' := by
    show (((1 : GL (OI m κ) K)) : Matrix (OI m κ) (OI m κ) K).BlockTriangular b
    rw [Units.val_one]
    exact Matrix.blockTriangular_one
  inv_mem' := by
    intro A hA
    have hA' : (A : Matrix (OI m κ) (OI m κ) K).BlockTriangular b := hA
    haveI : Invertible (A : Matrix (OI m κ) (OI m κ) K) := A.invertible
    show (((A⁻¹ : GL (OI m κ) K)) : Matrix (OI m κ) (OI m κ) K).BlockTriangular b
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hA'

/-- Block unitriangular elements: `A i j = δ_ij` whenever `b j ≤ b i`. -/
@[expose] def uniGL (b : OI m κ → ℕ) : Subgroup (GL (OI m κ) K) where
  carrier := {A | ∀ i j, b j ≤ b i → (A : Matrix (OI m κ) (OI m κ) K) i j = (1 : Matrix _ _ K) i j}
  mul_mem' := by
    intro A B hA hB i j hij
    rw [Units.val_mul, Matrix.mul_apply]
    have : ∀ k, (A : Matrix (OI m κ) (OI m κ) K) i k * (B : Matrix (OI m κ) (OI m κ) K) k j
        = (1 : Matrix (OI m κ) (OI m κ) K) i k * (1 : Matrix (OI m κ) (OI m κ) K) k j := by
      intro k
      by_cases hk : b k ≤ b i
      · rw [hA i k hk]
        by_cases hki : i = k
        · subst hki; rw [hB i j hij]
        · simp [Matrix.one_apply_ne hki]
      · push Not at hk
        rw [hB k j (le_trans hij hk.le)]
        by_cases hkj : k = j
        · subst hkj; exact absurd hij (not_le.2 hk)
        · simp [Matrix.one_apply_ne hkj]
    rw [Finset.sum_congr rfl (fun k _ => this k), ← Matrix.mul_apply, Matrix.one_mul]
  one_mem' := by
    intro i j _
    rfl
  inv_mem' := by
    intro A hA i j hij
    have hbt : (A : Matrix (OI m κ) (OI m κ) K).BlockTriangular b := by
      intro i j hij
      rw [hA i j hij.le]
      exact Matrix.one_apply_ne (fun h => by subst h; exact lt_irrefl _ hij)
    haveI : Invertible (A : Matrix (OI m κ) (OI m κ) K) := A.invertible
    have hinv : (((A⁻¹ : GL (OI m κ) K)) : Matrix (OI m κ) (OI m κ) K).BlockTriangular b := by
      rw [Matrix.coe_units_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular hbt
    have h1 : (((A⁻¹ : GL (OI m κ) K)) : Matrix (OI m κ) (OI m κ) K) *
        (A : Matrix (OI m κ) (OI m κ) K) = 1 := Units.inv_mul A
    have := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply] at this
    rw [← this]
    symm
    rw [Finset.sum_eq_single j]
    · rw [hA j j le_rfl]; simp
    · intro k _ hkj
      by_cases hik : b i ≤ b k
      · rw [hA k j (le_trans hij hik)]
        simp [Matrix.one_apply_ne hkj]
      · push Not at hik
        rw [hinv hik]; simp
    · intro h; exact absurd (Finset.mem_univ j) h

/-- `P⁺`: isometries stabilising the flag `X < X ⊕ V₀`. -/
@[expose] def Pg (m : ℕ) (M₀ : Matrix κ κ K) : Subgroup (GL (OI m κ) K) := OG m M₀ ⊓ btGL rk
/-- `P⁻`: isometries stabilising the flag `Y < Y ⊕ V₀`. -/
@[expose] def Pm (m : ℕ) (M₀ : Matrix κ κ K) : Subgroup (GL (OI m κ) K) := OG m M₀ ⊓ btGL rkd
/-- Levi factor `GL(X) × O(V₀)` inside the isometry group. -/
@[expose] def Lg (m : ℕ) (M₀ : Matrix κ κ K) : Subgroup (GL (OI m κ) K) :=
  OG m M₀ ⊓ btGL rk ⊓ btGL rkd
/-- Unipotent radical of `P⁺`. -/
@[expose] def Rp (m : ℕ) (M₀ : Matrix κ κ K) : Subgroup (GL (OI m κ) K) := OG m M₀ ⊓ uniGL rk
/-- Unipotent radical of `P⁻`. -/
@[expose] def Rm (m : ℕ) (M₀ : Matrix κ κ K) : Subgroup (GL (OI m κ) K) := OG m M₀ ⊓ uniGL rkd

theorem uniGL_bt {b : OI m κ → ℕ} {A : GL (OI m κ) K} (hA : A ∈ uniGL b) :
    (A : Matrix (OI m κ) (OI m κ) K).BlockTriangular b := by
  intro i j hij
  rw [hA i j hij.le]
  exact Matrix.one_apply_ne (fun h => by subst h; exact lt_irrefl _ hij)

theorem rk_le_two (i : OI m κ) : rk i ≤ 2 := by
  rcases i with (_ | _) | _ <;> simp [rk]

theorem Rp_le_Pg (M₀ : Matrix κ κ K) : Rp m M₀ ≤ Pg m M₀ :=
  fun _ hx => ⟨hx.1, uniGL_bt hx.2⟩

theorem Rm_le_Pm (M₀ : Matrix κ κ K) : Rm m M₀ ≤ Pm m M₀ :=
  fun _ hx => ⟨hx.1, uniGL_bt hx.2⟩

theorem Lg_le_Pg (M₀ : Matrix κ κ K) : Lg m M₀ ≤ Pg m M₀ :=
  fun _ hx => ⟨hx.1.1, hx.1.2⟩

theorem Lg_le_Pm (M₀ : Matrix κ κ K) : Lg m M₀ ≤ Pm m M₀ :=
  fun _ hx => ⟨hx.1.1, hx.2⟩

theorem Lg_blockdiag {M₀ : Matrix κ κ K} {l : GL (OI m κ) K} (hl : l ∈ Lg m M₀)
    {i j : OI m κ} (h : rk i ≠ rk j) : (l : Matrix (OI m κ) (OI m κ) K) i j = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · have := rk_le_two i
    have := rk_le_two j
    exact hl.2 (show rkd j < rkd i by simp only [rkd]; omega)
  · exact hl.1.2 h

theorem conj_uniGL (b : OI m κ → ℕ) {l u : GL (OI m κ) K}
    (hl : ∀ i j, b i ≠ b j → (l : Matrix (OI m κ) (OI m κ) K) i j = 0)
    (hl' : ∀ i j, b i ≠ b j → ((l⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) i j = 0)
    (hu : u ∈ uniGL b) : l * u * l⁻¹ ∈ uniGL b := by
  intro i j hij
  have key : ∀ k k', (l : Matrix (OI m κ) (OI m κ) K) i k * (u : Matrix (OI m κ) (OI m κ) K) k k' *
      ((l⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) k' j =
      (l : Matrix (OI m κ) (OI m κ) K) i k * (1 : Matrix (OI m κ) (OI m κ) K) k k' *
      ((l⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) k' j := by
    intro k k'
    by_cases h1 : b i = b k
    · by_cases h2 : b k' = b j
      · rw [hu k k' (by omega)]
      · rw [hl' k' j h2, mul_zero, mul_zero]
    · rw [hl i k h1]; simp
  have e : ((l * u * l⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) i j =
      (((l : Matrix (OI m κ) (OI m κ) K) * 1 *
        ((l⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) : Matrix (OI m κ) (OI m κ) K)) i j := by
    simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun k _ => key k k'))
  rw [e, Matrix.mul_one, Units.mul_inv]

theorem rkd_lt_iff (i j : OI m κ) : rkd j < rkd i ↔ rk i < rk j := by
  have := rk_le_two i; have := rk_le_two j; simp only [rkd]; omega

/-- block-diagonal part -/
@[expose] def bdM (A : Matrix (OI m κ) (OI m κ) K) : Matrix (OI m κ) (OI m κ) K :=
  Matrix.of fun i j => if rk i = rk j then A i j else 0

theorem bdM_mul {A B : Matrix (OI m κ) (OI m κ) K} (hA : A.BlockTriangular rkd)
    (hB : B.BlockTriangular rkd) : bdM (A * B) = bdM A * bdM B := by
  ext i j
  simp only [bdM, Matrix.of_apply, Matrix.mul_apply]
  by_cases hij : rk i = rk j
  · rw [if_pos hij]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hik : rk i = rk k
    · rw [if_pos hik, if_pos (hik.symm.trans hij)]
    · rw [if_neg hik, zero_mul]
      rcases lt_or_gt_of_ne hik with h | h
      · rw [hA ((rkd_lt_iff i k).2 h), zero_mul]
      · rw [hB ((rkd_lt_iff k j).2 (hij ▸ h)), mul_zero]
  · rw [if_neg hij]
    symm; apply Finset.sum_eq_zero; intro k _
    by_cases h1 : rk i = rk k
    · rw [if_neg (fun h2 => hij (h1.trans h2)), mul_zero]
    · rw [if_neg h1, zero_mul]

theorem bdM_one : bdM (1 : Matrix (OI m κ) (OI m κ) K) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [bdM]
  · simp [bdM, Matrix.one_apply_ne h]


/-- projection onto the block of rank `t` -/
@[expose] def prb (t : ℕ) (v : OI m κ → K) : OI m κ → K := fun j => if rk j = t then v j else 0

theorem bdM_mulVec_apply (A : Matrix (OI m κ) (OI m κ) K) (v : OI m κ → K) (i : OI m κ) :
    (bdM A *ᵥ v) i = (A *ᵥ prb (rk i) v) i := by
  simp only [Matrix.mulVec, dotProduct, bdM, Matrix.of_apply, prb]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : rk i = rk j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

theorem lower_zero {h : Matrix (OI m κ) (OI m κ) K} (hlow : h.BlockTriangular rkd) (t : ℕ)
    (w : OI m κ → K) (hw : ∀ j, rk j ≤ t → w j = 0) (i : OI m κ) (hi : rk i ≤ t) :
    (h *ᵥ w) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero; intro j _
  by_cases hj : rk j ≤ t
  · rw [hw j hj, mul_zero]
  · push Not at hj
    rw [hlow ((rkd_lt_iff i j).2 (lt_of_le_of_lt hi hj)), zero_mul]

theorem Qf_bdM (M₀ : Matrix κ κ K) {h : Matrix (OI m κ) (OI m κ) K}
    (hlow : h.BlockTriangular rkd) (hO : ∀ v, Qf M₀ (h *ᵥ v) = Qf M₀ v) (v : OI m κ → K) :
    Qf M₀ (bdM h *ᵥ v) = Qf M₀ v := by
  set wX := prb 0 v with hwX
  set wZ := prb 1 v with hwZ
  set wY := prb 2 v with hwY
  have c1 : vx (bdM h *ᵥ v) = vx (h *ᵥ wX) := by
    funext i; have := bdM_mulVec_apply h v (Sum.inl (Sum.inl i)); simpa [rk, vx] using this
  have c2 : vz (bdM h *ᵥ v) = vz (h *ᵥ wZ) := by
    funext i; have := bdM_mulVec_apply h v (Sum.inl (Sum.inr i)); simpa [rk, vz] using this
  have c3 : vy (bdM h *ᵥ v) = vy (h *ᵥ wY) := by
    funext i; have := bdM_mulVec_apply h v (Sum.inr i); simpa [rk, vy] using this
  have f1 : vx (h *ᵥ wZ) = 0 := by
    funext i
    exact lower_zero hlow 0 wZ (fun j hj => by simp [hwZ, prb]; intro h1; omega) _ (by simp [rk])
  have f2 : vx (h *ᵥ wY) = 0 := by
    funext i
    exact lower_zero hlow 1 wY (fun j hj => by simp [hwY, prb]; intro h1; omega) _ (by simp [rk])
  have f3 : vz (h *ᵥ wY) = 0 := by
    funext i
    exact lower_zero hlow 1 wY (fun j hj => by simp [hwY, prb]; intro h1; omega) _ (by simp [rk])
  have e1 : vx wX = vx v := by funext i; simp [hwX, prb, vx, rk]
  have e2 : vy wY = vy v := by funext i; simp [hwY, prb, vy, rk]
  have e3 : vz wZ = vz v := by funext i; simp [hwZ, prb, vz, rk]
  have g1 : vz wX = 0 := by funext i; simp [hwX, prb, vz, rk]
  have g2 : vy wX = 0 := by funext i; simp [hwX, prb, vy, rk]
  have g3 : vx wY = 0 := by funext i; simp [hwY, prb, vx, rk]
  have g4 : vz wY = 0 := by funext i; simp [hwY, prb, vz, rk]
  have g5 : vx wZ = 0 := by funext i; simp [hwZ, prb, vx, rk]
  have g6 : vy wZ = 0 := by funext i; simp [hwZ, prb, vy, rk]
  have hZ : Qf M₀ (h *ᵥ wZ) = Qf M₀ wZ := hO wZ
  have hZ' : vz (h *ᵥ wZ) ⬝ᵥ (M₀ *ᵥ vz (h *ᵥ wZ)) = vz v ⬝ᵥ (M₀ *ᵥ vz v) := by
    have := hZ
    simp only [Qf, f1, g5, g6, e3, zero_dotProduct, zero_add] at this
    exact this
  have hP : Pf M₀ (h *ᵥ wX) (h *ᵥ wY) = Pf M₀ wX wY := by
    have a1 := Qf_add M₀ (h *ᵥ wX) (h *ᵥ wY)
    have a2 := Qf_add M₀ wX wY
    rw [← Matrix.mulVec_add, hO, hO wX, hO wY] at a1
    linear_combination a2 - a1
  have hpf : vx (h *ᵥ wX) ⬝ᵥ vy (h *ᵥ wY) = vx v ⬝ᵥ vy v := by
    have := hP
    simp only [Pf, f2, f3, g1, g2, g3, g4, e1, e2, Matrix.mulVec_zero, dotProduct_zero,
      zero_dotProduct, add_zero, Pi.zero_apply] at this
    simpa using this
  simp only [Qf, c1, c2, c3]
  rw [hpf, hZ']

/-- `P⁻ = L ⋉ R⁻`. -/
theorem Pm_decomp (M₀ : Matrix κ κ K) {p : GL (OI m κ) K} (hp : p ∈ Pm m M₀) :
    ∃ l ∈ Lg m M₀, ∃ r ∈ Rm m M₀, p = l * r := by
  obtain ⟨hO, hbt⟩ := hp
  have hbt' : (p : Matrix (OI m κ) (OI m κ) K).BlockTriangular rkd := hbt
  have hbti : ((p⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K).BlockTriangular rkd :=
    (btGL rkd).inv_mem hbt
  let l : GL (OI m κ) K := ⟨bdM (p : Matrix _ _ K), bdM ((p⁻¹ : GL (OI m κ) K) : Matrix _ _ K),
    by rw [← bdM_mul hbt' hbti, Units.mul_inv, bdM_one],
    by rw [← bdM_mul hbti hbt', Units.inv_mul, bdM_one]⟩
  have hl : (l : Matrix (OI m κ) (OI m κ) K) = bdM (p : Matrix _ _ K) := rfl
  have hli : ((l⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) =
      bdM ((p⁻¹ : GL (OI m κ) K) : Matrix _ _ K) := rfl
  have hlO : l ∈ OG m M₀ := by
    intro v
    rw [hl]
    exact Qf_bdM M₀ hbt' (hO) v
  have hl1 : l ∈ btGL rk := by
    intro i j hij
    show bdM (p : Matrix _ _ K) i j = 0
    simp [bdM, (ne_of_gt hij)]
  have hl2 : l ∈ btGL rkd := by
    intro i j hij
    show bdM (p : Matrix _ _ K) i j = 0
    have := (rkd_lt_iff i j).1 hij
    simp [bdM, (ne_of_lt this)]
  have hlL : l ∈ Lg m M₀ := ⟨⟨hlO, hl1⟩, hl2⟩
  refine ⟨l, hlL, l⁻¹ * p, ⟨(OG m M₀).mul_mem ((OG m M₀).inv_mem hlO) hO, ?_⟩, by group⟩
  intro i j hij
  have hrk : rk i ≤ rk j := by
    have := rk_le_two i; have := rk_le_two j; simp only [rkd] at hij; omega
  have h1 : (((p⁻¹ * p : GL (OI m κ) K)) : Matrix (OI m κ) (OI m κ) K) i j = (1 : Matrix _ _ K) i j := by
    rw [inv_mul_cancel]; rfl
  rw [← h1]
  simp only [Units.val_mul, hli, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [bdM, Matrix.of_apply]
  by_cases hik : rk i = rk k
  · rw [if_pos hik]
  · rw [if_neg hik, zero_mul]
    rcases lt_or_gt_of_ne hik with h | h
    · rw [hbti ((rkd_lt_iff i k).2 h), zero_mul]
    · have : rkd j < rkd k := (rkd_lt_iff k j).2 (lt_of_lt_of_le h hrk)
      rw [hbt' this, mul_zero]

theorem Lg_conj_Rp (M₀ : Matrix κ κ K) {l u : GL (OI m κ) K} (hl : l ∈ Lg m M₀)
    (hu : u ∈ Rp m M₀) : l * u * l⁻¹ ∈ Rp m M₀ :=
  ⟨(OG m M₀).mul_mem ((OG m M₀).mul_mem hl.1.1 hu.1) ((OG m M₀).inv_mem hl.1.1),
   conj_uniGL rk (fun _ _ h => Lg_blockdiag hl h)
     (fun _ _ h => Lg_blockdiag ((Lg m M₀).inv_mem hl) h) hu.2⟩

theorem Lg_conj_Rm (M₀ : Matrix κ κ K) {l u : GL (OI m κ) K} (hl : l ∈ Lg m M₀)
    (hu : u ∈ Rm m M₀) : l * u * l⁻¹ ∈ Rm m M₀ := by
  have hrk : ∀ i j : OI m κ, rkd i ≠ rkd j → rk i ≠ rk j := by
    intro i j h h'; exact h (by simp only [rkd]; rw [h'])
  exact ⟨(OG m M₀).mul_mem ((OG m M₀).mul_mem hl.1.1 hu.1) ((OG m M₀).inv_mem hl.1.1),
   conj_uniGL rkd (fun _ _ h => Lg_blockdiag hl (hrk _ _ h))
     (fun _ _ h => Lg_blockdiag ((Lg m M₀).inv_mem hl) (hrk _ _ h)) hu.2⟩

end NikolovSegal.Quasisimple.Width.Om
