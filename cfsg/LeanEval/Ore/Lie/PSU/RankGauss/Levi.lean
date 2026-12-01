module

public import LeanEval.Ore.Lie.PSU.RankGauss.Radical
public import LeanEval.Ore.Lie.PSU.RankGauss.LeviEG

/-!
# SU_n rank induction: the Levi subgroup

Part of the Gauss-decomposition proof that every element of `SU_n(q)` is a commutator up to scalars (see `PSU.RankGaussCore`).  Main declarations: `dB`, `dI`, `xB`, `xG`, `UI`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {k : ℕ}

/-- block diagonal `diag(α, A, β)` -/
@[expose] def dB (α : K) (A : Matrix (Fin k) (Fin k) K) (β : K) : Matrix (Ix k) (Ix k) K :=
  blk3 α 0 0 0 A 0 0 0 β

theorem dB_mul (α α' : K) (A A' : Matrix (Fin k) (Fin k) K) (β β' : K) :
    dB α A β * dB α' A' β' = dB (α * α') (A * A') (β * β') := by
  unfold dB
  rw [blk3_mul]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp
  all_goals first | rfl | (funext i; simp) | skip

theorem dB_one : dB (1 : K) (1 : Matrix (Fin k) (Fin k) K) 1 = 1 := by
  unfold dB; rw [blk3_one]

/-- the group element `diag(α, A, β)` -/
@[expose] def dI (α : Kˣ) (A : GL (Fin k) K) (β : Kˣ) : GL (Ix k) K where
  val := dB (α : K) (A : Matrix (Fin k) (Fin k) K) (β : K)
  inv := dB ((α⁻¹ : Kˣ) : K) ((A⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) ((β⁻¹ : Kˣ) : K)
  val_inv := by
    rw [dB_mul]
    simp only [Units.mul_inv, Units.val_one]
    exact dB_one
  inv_val := by
    rw [dB_mul]
    simp only [Units.inv_mul, Units.val_one]
    exact dB_one

theorem coe_dI (α : Kˣ) (A : GL (Fin k) K) (β : Kˣ) :
    ((dI α A β : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) = dB (α : K) (A : Matrix (Fin k) (Fin k) K) (β : K) := rfl

theorem coe_dI_inv (α : Kˣ) (A : GL (Fin k) K) (β : Kˣ) :
    (((dI α A β)⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) =
      dB ((α⁻¹ : Kˣ) : K) ((A⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) ((β⁻¹ : Kˣ) : K) := rfl

theorem det_dB (α : K) (A : Matrix (Fin k) (Fin k) K) (β : K) : (dB α A β).det = α * A.det * β := by
  unfold dB; exact det_blk3_upper α 0 0 A 0 β

theorem dI_mem_UI (hσσ : ∀ x, σ (σ x) = x) (α : Kˣ) (A : GL (Fin k) K) (β : Kˣ)
    (hβ : (β : K) = (σ (α : K))⁻¹) (hA : A ∈ Un σ k) : dI α A β ∈ UI σ k := by
  have hA' : adjN σ (A : Matrix (Fin k) (Fin k) K) * Jn k * (A : Matrix (Fin k) (Fin k) K) = Jn k := hA
  have h1 : σ (α : K) * (β : K) = 1 := by
    rw [hβ]; exact mul_inv_cancel₀ ((map_ne_zero σ).2 α.ne_zero)
  have h2 : σ (β : K) * (α : K) = 1 := by
    rw [hβ, map_inv₀, hσσ]; exact inv_mul_cancel₀ α.ne_zero
  show adjI σ (dB (α : K) (A : Matrix (Fin k) (Fin k) K) (β : K)) * JI k *
    dB (α : K) (A : Matrix (Fin k) (Fin k) K) (β : K) = JI k
  unfold dB
  rw [adjI_blk3, JI_eq, blk3_mul, blk3_mul]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp
  all_goals first | rfl | (funext i; simp) | skip
  all_goals first | exact h1 | exact h2 | exact hA' | simp [Matrix.vecMul, dotProduct]

theorem conj_xB (α : Kˣ) (A : GL (Fin k) K) (β : Kˣ) (a : Fin k → K) (b : K) (c : Fin k → K) :
    (((dI α A β)⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) * blk3 1 a b 0 1 c 0 0 1 *
      ((dI α A β : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) =
    blk3 1 (((α⁻¹ : Kˣ) : K) • (a ᵥ* (A : Matrix (Fin k) (Fin k) K))) (((α⁻¹ : Kˣ) : K) * b * (β : K))
      0 1 ((β : K) • (((A⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ c)) 0 0 1 := by
  rw [coe_dI_inv, coe_dI]
  unfold dB
  rw [blk3_mul, blk3_mul]
  have hα : ((α⁻¹ : Kˣ) : K) * (α : K) = 1 := by simp
  have hβ : ((β⁻¹ : Kˣ) : K) * (β : K) = 1 := by simp
  have hA : ((A⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) * (A : Matrix (Fin k) (Fin k) K) = 1 := by
    rw [← Units.val_mul]; simp
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [Matrix.vecMul_zero, Matrix.zero_vecMul, dotProduct_zero, zero_dotProduct,
    Matrix.mulVec_zero, Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.vecMul_one, Matrix.mul_one,
    Matrix.one_mul, hα, hβ, hA, -Matrix.coe_units_inv]
  all_goals try rfl
  all_goals try exact hA
  all_goals try (funext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]; try ring)

theorem coe_xG (a : Fin k → K) (b : K) :
    ((xG σ a b : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) = blk3 1 a b 0 1 (cvec σ a) 0 0 1 := rfl

/-- normalisation of the radical by a block-diagonal element of `SU` -/
theorem hN_R (hσσ : ∀ x, σ (σ x) = x) {α : Kˣ} {A : GL (Fin k) K} {β : Kˣ}
    (hh : dI α A β ∈ SUI σ k) {x : GL (Ix k) K} (hx : x ∈ RI σ hσσ k) :
    (dI α A β)⁻¹ * x * dI α A β ∈ RI σ hσσ k := by
  obtain ⟨a, b, hab, rfl⟩ := hx
  have hS : (dI α A β)⁻¹ * xG σ a b * dI α A β ∈ SUI σ k :=
    (SUI σ k).mul_mem ((SUI σ k).mul_mem ((SUI σ k).inv_mem hh) (xG_mem_SUI hσσ hab)) hh
  have hco : (((dI α A β)⁻¹ * xG σ a b * dI α A β : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) =
      blk3 1 (((α⁻¹ : Kˣ) : K) • (a ᵥ* (A : Matrix (Fin k) (Fin k) K))) (((α⁻¹ : Kˣ) : K) * b * (β : K))
      0 1 ((β : K) • (((A⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) *ᵥ cvec σ a)) 0 0 1 := by
    rw [Units.val_mul, Units.val_mul, coe_xG]
    exact conj_xB α A β a b (cvec σ a)
  have hU := hS.1
  change adjI σ _ * JI k * _ = JI k at hU
  rw [hco] at hU
  obtain ⟨hc, hv⟩ := shape_R hσσ hU
  refine ⟨_, _, hv, ?_⟩
  apply Units.ext
  rw [hco, coe_xG, hc]

theorem centralizer_R (hσσ : ∀ x, σ (σ x) = x) {α : Kˣ} {A : GL (Fin k) K} {β : Kˣ}
    (hspec : ∀ v : Fin k → K, v ᵥ* (A : Matrix (Fin k) (Fin k) K) = (α : K) • v → v = 0)
    (hne : (α : K) ≠ β) {z : GL (Ix k) K} (hz : z ∈ RI σ hσσ k)
    (hc : z * dI α A β = dI α A β * z) : z = 1 := by
  obtain ⟨a, b, hab, rfl⟩ := hz
  have h1 : (dI α A β)⁻¹ * xG σ a b * dI α A β = xG σ a b := by
    rw [mul_assoc, hc, ← mul_assoc, inv_mul_cancel, one_mul]
  have h2 := congrArg (fun X : GL (Ix k) K => (X : Matrix (Ix k) (Ix k) K)) h1
  simp only [Units.val_mul] at h2
  rw [coe_xG, conj_xB] at h2
  obtain ⟨-, h12, h13, -⟩ := blk3_inj h2
  have ha : a = 0 := by
    apply hspec
    have : ((α⁻¹ : Kˣ) : K) • (a ᵥ* (A : Matrix (Fin k) (Fin k) K)) = a := h12
    calc a ᵥ* (A : Matrix (Fin k) (Fin k) K) = (α : K) • (((α⁻¹ : Kˣ) : K) • (a ᵥ* (A : Matrix (Fin k) (Fin k) K))) := by
          rw [smul_smul]; simp
      _ = (α : K) • a := by rw [this]
  have hb : b = 0 := by
    have : ((α⁻¹ : Kˣ) : K) * b * (β : K) = b := h13
    have h3 : b * ((β : K) - α) = 0 := by
      have h4 : (α : K) * (((α⁻¹ : Kˣ) : K) * b * (β : K)) = (α : K) * b := by rw [this]
      have h5 : (α : K) * (((α⁻¹ : Kˣ) : K)) = 1 := by simp
      linear_combination h4 - b * (β : K) * h5 + 0
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h).symm hne
  subst ha; subst hb
  exact xG_zero

theorem R_conj_surj [Finite K] (hσσ : ∀ x, σ (σ x) = x) {α : Kˣ} {A : GL (Fin k) K} {β : Kˣ}
    (hh : dI α A β ∈ SUI σ k)
    (hspec : ∀ v : Fin k → K, v ᵥ* (A : Matrix (Fin k) (Fin k) K) = (α : K) • v → v = 0)
    (hne : (α : K) ≠ β) :
    ∀ y ∈ RI σ hσσ k, ∃ X ∈ RI σ hσσ k, X * dI α A β * X⁻¹ = dI α A β * y := by
  haveI : Finite (RI σ hσσ k) := inferInstance
  exact SU3.conj_surj_abstract (RI σ hσσ k) (dI α A β) (fun x hx => hN_R hσσ hh hx)
    (fun z hz hc => centralizer_R hσσ hspec hne hz hc)

end CFSG.LeanEval.Ore.SUn
