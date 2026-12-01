module

public import LeanEval.FiveTransitive.LieBXHeis
public import LeanEval.FiveTransitive.LieDXSieg

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BX

open QuadraticMap Matrix CFSG.Applications.LeanEval.FiveTransitive.SL2

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] (QW : QuadraticForm K W)

/-- The pairing `p · r'` on `V2`. -/
@[expose] noncomputable def bilT (K W : Type) [Field K] [AddCommGroup W] [Module K W] :
    LinearMap.BilinForm K (V2 K W) :=
  LinearMap.mk₂ K (fun x y => x.1 0 * y.2.2 0 + x.1 1 * y.2.2 1)
    (fun x x' y => by simp only [Prod.fst_add, Pi.add_apply]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.snd_add, Pi.add_apply]; ring)
    (fun c x y => by simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring)

/-- `Qv` as a quadratic form. -/
@[expose] noncomputable def Qabs : QuadraticForm K (V2 K W) :=
  (bilT K W).toQuadraticMap +
    QW.comp ((LinearMap.fst K W (Fin 2 → K)).comp (LinearMap.snd K (Fin 2 → K) (W × (Fin 2 → K))))

theorem Qabs_apply (x : V2 K W) : Qabs QW x = Qv QW x := by
  simp [Qabs, bilT, Qv]

theorem polar_Qabs (x y : V2 K W) : polar (Qabs QW) x y =
    x.1 0 * y.2.2 0 + x.1 1 * y.2.2 1 + (y.1 0 * x.2.2 0 + y.1 1 * x.2.2 1) + polar QW x.2.1 y.2.1 := by
  simp [Qabs, bilT, QuadraticMap.polar]
  ring

/-- Basis vectors of `V2`. -/
@[expose] def E0 : V2 K W := (![1, 0], 0, 0)
@[expose] def E1 : V2 K W := (![0, 1], 0, 0)
@[expose] def F0 : V2 K W := (0, 0, ![1, 0])
@[expose] def F1 : V2 K W := (0, 0, ![0, 1])
/-- A vector of `W` as a vector of `V2`. -/
@[expose] def Wv (w : W) : V2 K W := (0, w, 0)

theorem Qabs_cE0 (c : K) : Qabs QW (c • (E0 : V2 K W)) = 0 := by simp [Qabs_apply, Qv, E0]
theorem Qabs_cE1 (c : K) : Qabs QW (c • (E1 : V2 K W)) = 0 := by simp [Qabs_apply, Qv, E1]
theorem Qabs_F0 : Qabs QW (F0 : V2 K W) = 0 := by simp [Qabs_apply, Qv, F0]
theorem Qabs_F1 : Qabs QW (F1 : V2 K W) = 0 := by simp [Qabs_apply, Qv, F1]
theorem Qabs_Wv (w : W) : Qabs QW (Wv w : V2 K W) = QW w := by simp [Qabs_apply, Qv, Wv]

theorem sing_tU (c : K) : Siegel.Sing (Qabs QW) (c • (E0 : V2 K W)) (F1 : V2 K W) :=
  ⟨Qabs_cE0 QW c, Qabs_F1 QW, by simp [polar_Qabs, E0, F1]⟩

theorem sing_tL (c : K) : Siegel.Sing (Qabs QW) (c • (E1 : V2 K W)) (F0 : V2 K W) :=
  ⟨Qabs_cE1 QW c, Qabs_F0 QW, by simp [polar_Qabs, E1, F0]⟩

theorem Lequiv_tU_eq_TS (c : K) :
    Lequiv (tU c) (1 : W ≃ₗ[K] W) = Siegel.TS (sing_tU QW c) := by
  apply LinearEquiv.ext
  intro x
  rw [Lequiv_apply, Lmap_apply, Siegel.TS_apply, Siegel.nl_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> simp [tU, polar_Qabs, E0, F1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · simp [polar_Qabs, E0, F1]
  · funext i
    fin_cases i <;> simp [tU, rmat, polar_Qabs, E0, F1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem Lequiv_tL_eq_TS (c : K) :
    Lequiv (tL c) (1 : W ≃ₗ[K] W) = Siegel.TS (sing_tL QW c) := by
  apply LinearEquiv.ext
  intro x
  rw [Lequiv_apply, Lmap_apply, Siegel.TS_apply, Siegel.nl_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> simp [tL, polar_Qabs, E1, F0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · simp [polar_Qabs, E1, F0]
  · funext i
    fin_cases i <;> simp [tL, rmat, polar_Qabs, E1, F0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem isoQ_Qabs : Siegel.isoQ (Qabs QW) = isoV2 QW := by
  ext A
  simp only [Siegel.isoQ, Subgroup.mem_mk, Set.mem_setOf_eq, mem_isoV2, Qabs_apply]
  rfl

theorem phiT_tU_mem_omega (u u' : W) (hu : QW u = 0) (hu' : QW u' = 0) (huu : polar QW u u' = 1) (c : K) :
    Lequiv (tU c) (1 : W ≃ₗ[K] W) ∈ ⁅isoV2 QW, isoV2 QW⁆ := by
  rw [Lequiv_tU_eq_TS, ← isoQ_Qabs]
  refine Siegel.TS_mem_commutator (c := (Wv u : V2 K W)) (d := (Wv u' : V2 K W))
    ⟨Qabs_cE0 QW c, by rw [Qabs_Wv]; exact hu, by simp [polar_Qabs, E0, Wv]⟩
    ⟨by rw [Qabs_Wv]; exact hu', Qabs_F1 QW, by simp [polar_Qabs, F1, Wv]⟩
    (sing_tU QW c) (by simp [polar_Qabs, E0, Wv]) (by simp [polar_Qabs, F1, Wv])
    (by simp [polar_Qabs, Wv, huu])

theorem phiT_tL_mem_omega (u u' : W) (hu : QW u = 0) (hu' : QW u' = 0) (huu : polar QW u u' = 1) (c : K) :
    Lequiv (tL c) (1 : W ≃ₗ[K] W) ∈ ⁅isoV2 QW, isoV2 QW⁆ := by
  rw [Lequiv_tL_eq_TS, ← isoQ_Qabs]
  refine Siegel.TS_mem_commutator (c := (Wv u : V2 K W)) (d := (Wv u' : V2 K W))
    ⟨Qabs_cE1 QW c, by rw [Qabs_Wv]; exact hu, by simp [polar_Qabs, E1, Wv]⟩
    ⟨by rw [Qabs_Wv]; exact hu', Qabs_F0 QW, by simp [polar_Qabs, F0, Wv]⟩
    (sing_tL QW c) (by simp [polar_Qabs, E1, Wv]) (by simp [polar_Qabs, F0, Wv])
    (by simp [polar_Qabs, Wv, huu])

theorem phiT_mem_omega (u u' : W) (hu : QW u = 0) (hu' : QW u' = 0) (huu : polar QW u u' = 1)
    (γ : Matrix.SpecialLinearGroup (Fin 2) K) : phiT γ ∈ ⁅isoV2 QW, isoV2 QW⁆ :=
  SL2.image_mem_of_gens phiT _ (fun c => phiT_tU_mem_omega QW u u' hu hu' huu c)
    (fun c => phiT_tL_mem_omega QW u u' hu hu' huu c) γ

end CFSG.Applications.LeanEval.FiveTransitive.BX
