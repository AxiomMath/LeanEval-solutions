module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelTrail
public import LeanEval.Ore.Lie.PSU.RankGauss.StepOne

/-!
# SU₆ Siegel cell, tower (S2): decomposition and Levi conjugation
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] {k : ℕ}

theorem dB_conj_U (C Ci : Matrix (Fin k) (Fin k) K) (hCi : C * Ci = 1) (a : Fin k → K) (b : K)
    (c : Fin k → K) :
    dB 1 C 1 * blk3 1 a b 0 1 c 0 0 1 * dB 1 Ci 1 = blk3 1 (a ᵥ* Ci) b 0 1 (C *ᵥ c) 0 0 1 := by
  unfold dB
  rw [blk3_mul, blk3_mul]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · funext j; simp [Matrix.vecMul, dotProduct, Matrix.mulVec, Finset.sum_comm, Matrix.one_apply]
  · simp
  · funext i; simp
  · ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hCi i) j
  · funext i; simp [Matrix.mulVec, dotProduct]
  · simp
  · funext j; simp [Matrix.vecMul, dotProduct]
  · simp

theorem dB_conj_L (C Ci : Matrix (Fin k) (Fin k) K) (hCi : C * Ci = 1) (p : Fin k → K) (s : K)
    (t : Fin k → K) :
    dB 1 C 1 * blk3 1 0 0 p 1 0 s t 1 * dB 1 Ci 1 = blk3 1 0 0 (C *ᵥ p) 1 0 s (t ᵥ* Ci) 1 := by
  unfold dB
  rw [blk3_mul, blk3_mul]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · funext j; simp [Matrix.vecMul, dotProduct]
  · simp
  · funext i; simp [Matrix.mulVec, dotProduct]
  · ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hCi i) j
  · funext i; simp
  · simp
  · funext j; simp [Matrix.vecMul, dotProduct]
  · simp

theorem uShape_conj (C Ci : Matrix (Fin k) (Fin k) K) (hCi : C * Ci = 1) {X : Matrix (Ix k) (Ix k) K}
    (hX : UShape X) : UShape (dB 1 C 1 * X * dB 1 Ci 1) := by
  obtain ⟨a, b, c, rfl⟩ := hX
  exact ⟨_, _, _, dB_conj_U C Ci hCi a b c⟩

theorem lShape_conj (C Ci : Matrix (Fin k) (Fin k) K) (hCi : C * Ci = 1) {Z : Matrix (Ix k) (Ix k) K}
    (hZ : LShape Z) : LShape (dB 1 C 1 * Z * dB 1 Ci 1) := by
  obtain ⟨p, s, t, rfl⟩ := hZ
  exact ⟨_, _, _, dB_conj_L C Ci hCi p s t⟩

variable [Finite K] {σ : K →+* K}

/-- **DC.**  An element of `SU_{k+2}` with last diagonal entry `1` is `dB 1 M 1 · X · Z`. -/
theorem decomp_shape (hσσ : ∀ x, σ (σ x) = x) {g : GL (Fin (k + 2)) K} (hg : g ∈ SUn σ (k + 2))
    (h33 : (g : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (Fin.last (k + 1)) (Fin.last (k + 1)) = 1) :
    ∃ M : GL (Fin k) K, M ∈ SUn σ k ∧ ∃ X Z : Matrix (Ix k) (Ix k) K, UShape X ∧ LShape Z ∧
      rx k (g : Matrix (Fin (k + 2)) (Fin (k + 2)) K) =
        dB 1 (M : Matrix (Fin k) (Fin k) K) 1 * X * Z := by
  have hΦ : Φ K k g ∈ SUI σ k := (Φ_mem_SUI k g).2 hg
  have h33I : ((Φ K k g : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) (.inr (.inr ())) (.inr (.inr ())) = 1 :=
    h33
  obtain ⟨M, hM, x, hx, z, hz, hgd⟩ := levi_decomp hσσ hΦ h33I
  obtain ⟨a, b, hab, rfl⟩ := hx
  obtain ⟨y0, ⟨a', b', hab', rfl⟩, rfl⟩ := mem_RI'.1 hz
  refine ⟨M, hM, blk3 1 a b 0 1 (cvec σ a) 0 0 1,
    blk3 1 0 0 (fun i => -σ (a' i)) 1 0 b' (a' ᵥ* (Jn k : Matrix (Fin k) (Fin k) K)) 1,
    ⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩, ?_⟩
  have := congrArg (fun A : GL (Ix k) K => (A : Matrix (Ix k) (Ix k) K)) hgd
  simp only [Units.val_mul, coe_dI, coe_Jg, coe_xG] at this
  rw [← JI_xB_JI (σ := σ) a' b']
  show ((Φ K k g : GL (Ix k) K) : Matrix (Ix k) (Ix k) K) = _
  rw [this]
  simp [dB, xB]

/-- **CJ.**  Conjugating by a Levi-embedded `C ∈ U_k` conjugates the core `M` by `C`. -/
theorem conj_decomp (hσσ : ∀ x, σ (σ x) = x) {g : GL (Fin (k + 2)) K} {M : GL (Fin k) K}
    {X Z : Matrix (Ix k) (Ix k) K} (hX : UShape X) (hZ : LShape Z)
    (hg : rx k (g : Matrix (Fin (k + 2)) (Fin (k + 2)) K) = dB 1 (M : Matrix (Fin k) (Fin k) K) 1 * X * Z)
    (C : GL (Fin k) K) (hC : C ∈ Un σ k) :
    ∃ c' ∈ Un σ (k + 2), ∃ X' Z' : Matrix (Ix k) (Ix k) K, UShape X' ∧ LShape Z' ∧
      rx k ((c' * g * c'⁻¹ : GL (Fin (k + 2)) K) : Matrix (Fin (k + 2)) (Fin (k + 2)) K) =
        dB 1 ((C * M * C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) 1 * X' * Z' := by
  have hdI : dI (1 : Kˣ) C (1 : Kˣ) ∈ UI σ k := dI_mem_UI hσσ 1 C 1 (by simp) hC
  refine ⟨(Φ K k).symm (dI 1 C 1), ?_, _, _, uShape_conj (C : Matrix (Fin k) (Fin k) K)
    ((C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) (by rw [← Units.val_mul]; simp) hX,
    lShape_conj (C : Matrix (Fin k) (Fin k) K) ((C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K)
      (by rw [← Units.val_mul]; simp) hZ, ?_⟩
  · have := (Φ_mem_UI (σ := σ) k ((Φ K k).symm (dI 1 C 1))).1 (by simpa using hdI)
    exact this
  · have hCi : (C : Matrix (Fin k) (Fin k) K) * ((C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) = 1 := by
      rw [← Units.val_mul]; simp
    have hCi' : ((C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) * (C : Matrix (Fin k) (Fin k) K) = 1 := by
      rw [← Units.val_mul]; simp
    have e1 : rx k ((((Φ K k).symm (dI 1 C 1)) * g * ((Φ K k).symm (dI 1 C 1))⁻¹ : GL (Fin (k + 2)) K) :
        Matrix (Fin (k + 2)) (Fin (k + 2)) K) =
        dB 1 (C : Matrix (Fin k) (Fin k) K) 1 * rx k (g : Matrix (Fin (k + 2)) (Fin (k + 2)) K) *
          dB 1 ((C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) 1 := by
      have hΦc : Φ K k ((Φ K k).symm (dI 1 C 1)) = dI 1 C 1 := MulEquiv.apply_symm_apply _ _
      have h2 : Φ K k (((Φ K k).symm (dI 1 C 1)) * g * ((Φ K k).symm (dI 1 C 1))⁻¹) =
          dI 1 C 1 * Φ K k g * (dI 1 C 1)⁻¹ := by rw [map_mul, map_mul, map_inv, hΦc]
      rw [← coe_Φ, h2, Units.val_mul, Units.val_mul, coe_dI, coe_dI_inv, coe_Φ]
      simp only [inv_one, Units.val_one]
    rw [e1, hg]
    set Dc := dB (1 : K) (C : Matrix (Fin k) (Fin k) K) 1
    set Dci := dB (1 : K) ((C⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K) 1
    have hDD : Dci * Dc = 1 := by rw [dB_mul]; simp [hCi', dB_one]
    calc Dc * (dB 1 (M : Matrix (Fin k) (Fin k) K) 1 * X * Z) * Dci
        = (Dc * dB 1 (M : Matrix (Fin k) (Fin k) K) 1 * Dci) * (Dc * X * Dci) * (Dc * Z * Dci) := by
          calc _ = Dc * dB 1 (M : Matrix (Fin k) (Fin k) K) 1 * (Dci * Dc) * X * (Dci * Dc) * Z * Dci := by
                rw [hDD]; simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [dB_mul, dB_mul]; simp [Matrix.mul_assoc]

end CFSG.LeanEval.Ore.SUn
