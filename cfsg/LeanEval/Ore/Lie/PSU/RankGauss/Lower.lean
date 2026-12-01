module

public import LeanEval.Ore.Lie.PSU.RankGauss.Levi

/-!
# SU_n rank induction: the lower unipotent part

Part of the Gauss-decomposition proof that every element of `SU_n(q)` is a commutator up to scalars (see `PSU.RankGaussCore`).  Main declarations: `Jg`, `JI`, `SUI`, `UI`, `conj_transfer`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {k : ℕ}

theorem JI_mul_self : (JI k : Matrix (Ix k) (Ix k) K) * JI k = 1 := by
  rw [JI_eq, blk3_mul, blk3_one]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [Jn_mul_self]
  all_goals first | rfl | (funext i; simp [Matrix.vecMul, dotProduct]) | skip

/-- the form as a group element -/
@[expose] def Jg (k : ℕ) : GL (Ix k) K where
  val := JI k
  inv := JI k
  val_inv := JI_mul_self
  inv_val := JI_mul_self

theorem coe_Jg : ((Jg k : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) = JI k := rfl

theorem Jg_inv : (Jg k : GL (Ix k) K)⁻¹ = Jg k := rfl

theorem adjI_JI : adjI σ (JI k : Matrix (Ix k) (Ix k) K) = JI k := by
  rw [JI_eq, adjI_blk3]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [adjN_Jn]
  all_goals first | rfl | (funext i; simp) | skip

theorem Jg_mem_UI : (Jg k : GL (Ix k) K) ∈ UI σ k := by
  show adjI σ (JI k) * JI k * JI k = JI k
  rw [adjI_JI, JI_mul_self, Matrix.one_mul]

theorem UI_normalizes_SUI {c : GL (Ix k) K} (hc : c ∈ UI σ k) {x : GL (Ix k) K} (hx : x ∈ SUI σ k) :
    c * x * c⁻¹ ∈ SUI σ k := by
  refine ⟨(UI σ k).mul_mem ((UI σ k).mul_mem hc hx.1) ((UI σ k).inv_mem hc), ?_⟩
  have h1 : (c : Matrix (Ix k) (Ix k) K).det * ((c⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul]; simp
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
  calc _ = ((c : Matrix (Ix k) (Ix k) K).det * ((c⁻¹ : GL (Ix k) K) : Matrix (Ix k) (Ix k) K).det) *
      (x : Matrix (Ix k) (Ix k) K).det := by ring
    _ = 1 := by rw [h1, one_mul, hx.2]

theorem JI_dB_JI (α : K) (A : Matrix (Fin k) (Fin k) K) (β : K) :
    JI k * dB α A β * JI k = dB β (Jn k * A * Jn k) α := by
  rw [JI_eq]; unfold dB
  rw [blk3_mul, blk3_mul]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp
  all_goals first | rfl | (funext i; simp [Matrix.vecMul, dotProduct]) | skip

theorem conj_transfer {G : Type*} [Group G] (j : G) (hj : j * j = 1) (d D0 X y0 : G)
    (hd : j * d * j = D0) (h : X * D0 * X⁻¹ = D0 * y0) :
    (j * X * j) * d * (j * X * j)⁻¹ = d * (j * y0 * j) := by
  have hji : j⁻¹ = j := inv_eq_of_mul_eq_one_right hj
  have hd' : d = j * D0 * j := by rw [← hd]; calc d = (j * j) * d * (j * j) := by rw [hj]; group
    _ = j * (j * d * j) * j := by group
  have : (j * X * j)⁻¹ = j * X⁻¹ * j := by simp [_root_.mul_inv_rev, hji, mul_assoc]
  rw [this, hd']
  calc j * X * j * (j * D0 * j) * (j * X⁻¹ * j) = j * (X * D0 * X⁻¹) * j := by
        calc _ = j * X * (j * j) * D0 * (j * j) * X⁻¹ * j := by group
          _ = _ := by rw [hj]; group
    _ = j * (D0 * y0) * j := by rw [h]
    _ = (j * D0 * j) * (j * y0 * j) := by
        calc _ = j * D0 * (j * j) * y0 * j := by rw [hj]; group
          _ = _ := by group

/-- the opposite radical -/
@[expose] def RI' (σ : K →+* K) (hσσ : ∀ x, σ (σ x) = x) (k : ℕ) : Subgroup (GL (Ix k) K) :=
  (RI σ hσσ k).map (MulAut.conj (Jg k)).toMonoidHom

theorem mem_RI' {hσσ : ∀ x, σ (σ x) = x} {y : GL (Ix k) K} :
    y ∈ RI' σ hσσ k ↔ ∃ y0 ∈ RI σ hσσ k, Jg k * y0 * Jg k = y := by
  constructor
  · rintro ⟨y0, hy0, rfl⟩
    exact ⟨y0, hy0, by simp [Jg_inv]⟩
  · rintro ⟨y0, hy0, rfl⟩
    exact ⟨y0, hy0, by simp [Jg_inv]⟩

theorem RI'_le_SUI (hσσ : ∀ x, σ (σ x) = x) : RI' σ hσσ k ≤ SUI σ k := by
  intro y hy
  obtain ⟨y0, hy0, rfl⟩ := mem_RI'.1 hy
  have := UI_normalizes_SUI (Jg_mem_UI (σ := σ) (k := k)) (RI_le_SUI hσσ hy0)
  simpa [Jg_inv] using this

theorem Jg_mul_self : (Jg k : GL (Ix k) K) * Jg k = 1 := by
  apply Units.ext; exact JI_mul_self

theorem R'_conj_surj [Finite K] (hσσ : ∀ x, σ (σ x) = x) {α : Kˣ} {A : GL (Fin k) K} {β : Kˣ}
    {d : GL (Ix k) K} (hd : Jg k * d * Jg k = dI α A β) (hh : dI α A β ∈ SUI σ k)
    (hspec : ∀ v : Fin k → K, v ᵥ* (A : Matrix (Fin k) (Fin k) K) = (α : K) • v → v = 0)
    (hne : (α : K) ≠ β) :
    ∀ y ∈ RI' σ hσσ k, ∃ B ∈ RI' σ hσσ k, B * d * B⁻¹ = d * y := by
  intro y hy
  obtain ⟨y0, hy0, rfl⟩ := mem_RI'.1 hy
  obtain ⟨X, hX, hXe⟩ := R_conj_surj hσσ hh hspec hne y0 hy0
  refine ⟨Jg k * X * Jg k, mem_RI'.2 ⟨X, hX, rfl⟩, ?_⟩
  have := conj_transfer (Jg k) Jg_mul_self d _ X y0 hd hXe
  have hinv : (Jg k * X * Jg k)⁻¹ = Jg k * X⁻¹ * Jg k := by
    simp [_root_.mul_inv_rev, Jg_inv, mul_assoc]
  rw [hinv]
  rw [hinv] at this
  exact this

theorem dI_mul (α α' : Kˣ) (A A' : GL (Fin k) K) (β β' : Kˣ) :
    dI α A β * dI α' A' β' = dI (α * α') (A * A') (β * β') := by
  apply Units.ext
  simp only [Units.val_mul, coe_dI]
  rw [dB_mul]

theorem dI_one : dI (1 : Kˣ) (1 : GL (Fin k) K) 1 = 1 := by
  apply Units.ext
  simp only [coe_dI]
  exact dB_one

theorem dI_inv (α : Kˣ) (A : GL (Fin k) K) (β : Kˣ) :
    (dI α A β)⁻¹ = dI α⁻¹ A⁻¹ β⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [dI_mul]; simp [dI_one]

theorem dI_eq_iff (α α' : Kˣ) (A A' : GL (Fin k) K) (β β' : Kˣ) :
    dI α A β = dI α' A' β' ↔ α = α' ∧ A = A' ∧ β = β' := by
  constructor
  · intro h
    have h' := congrArg (fun X : GL (Ix k) K => (X : Matrix (Ix k) (Ix k) K)) h
    simp only [coe_dI, dB] at h'
    obtain ⟨h1, -, -, -, h5, -, -, -, h9⟩ := blk3_inj h'
    exact ⟨Units.ext h1, Units.ext h5, Units.ext h9⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

end CFSG.LeanEval.Ore.SUn
