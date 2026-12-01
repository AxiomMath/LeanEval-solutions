module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.Suzuki
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.E.Frame
public import CFSG.LieType.Ree.SuzukiOrder
public import CFSG.LieType.Ree.SuzukiMatrixIdentities
public import CFSG.LieType.Ree.SuzukiOvoidAction

/-!
# Node family `lf-SR`, Suzuki: coordinates on the unipotent radical

`S(u,v) = suzukiSElt a K u v` (group law `S(u,v)S(c,d) = S(u+c, v+d+u^θ c)`, `θ = 2^{a+1}`),
`D(l) S(u,v) D(l)⁻¹ = S(l⁻¹u, (l⁻¹)^{θ+1} v)`, field automorphisms act coordinatewise.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.LieType.Ree NikolovSegal.Quasisimple.LargeField
  CFSG.SignalizerFunctorTheorem.NearModels.Suzuki

variable {a : ℕ} {K : Type} [Field K] [Finite K]

theorem sr_two (hK : Nat.card K = 2 ^ (2 * a + 1)) : (2 : K) = 0 := (suzuki_frob_data a hK).1

theorem sr_prod_alpha (hK : Nat.card K = 2 ^ (2 * a + 1)) : ∀ {n : ℕ} (f g : Fin n → K),
    ∃ w, prodFin (fun i => suzukiSElt a K (f i) (g i)) = suzukiSElt a K (∑ i, f i) w
  | 0, f, g => ⟨0, by simp [prodFin, suzukiSElt_zero_zero hK]⟩
  | n + 1, f, g => by
    obtain ⟨w, hw⟩ := sr_prod_alpha hK (fun i : Fin n => f i.succ) (fun i => g i.succ)
    refine ⟨g 0 + w + (f 0) ^ 2 ^ (a + 1) * ∑ i : Fin n, f i.succ, ?_⟩
    simp only [prodFin, List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ] at hw ⊢
    rw [hw, suzukiSElt_mul hK]

theorem sr_aut_S (hK : Nat.card K = 2 ^ (2 * a + 1)) (σ : K ≃+* K) (m : Kˣ) (u v : K) :
    (MulAut.conj (suzukiDElt a K m) * szFieldAut a K σ) (suzukiSElt a K u v) =
      suzukiSElt a K ((m⁻¹ : Kˣ) * σ u) (((m⁻¹ : Kˣ) : K) ^ (2 ^ (a + 1) + 1) * σ v) := by
  rw [MulAut.mul_apply, szFieldAut_S, MulAut.conj_apply, suzukiDElt_conj' hK]

/-- Layer 1: the `α`-coordinate of `[S(t,0), δ]`. -/
theorem sr_comm_layer1 (hK : Nat.card K = 2 ^ (2 * a + 1)) (σ : K ≃+* K) (m : Kˣ) (t : K) :
    ∃ w, twComm (MulAut.conj (suzukiDElt a K m) * szFieldAut a K σ) (suzukiSElt a K t 0) =
      suzukiSElt a K (t + (m⁻¹ : Kˣ) * σ t) w := by
  unfold twComm
  rw [sr_aut_S hK, suzukiSElt_inv hK, suzukiSElt_mul hK]
  simp only [map_zero, mul_zero]
  exact ⟨_, rfl⟩

/-- Layer 2: `[S(0,s), δ] = S(0, s + (m⁻¹)^{θ+1} σ s)`. -/
theorem sr_comm_layer2 (hK : Nat.card K = 2 ^ (2 * a + 1)) (σ : K ≃+* K) (m : Kˣ) (s : K) :
    twComm (MulAut.conj (suzukiDElt a K m) * szFieldAut a K σ) (suzukiSElt a K 0 s) =
      suzukiSElt a K 0 (s + ((m⁻¹ : Kˣ) : K) ^ (2 ^ (a + 1) + 1) * σ s) := by
  unfold twComm
  rw [sr_aut_S hK, suzukiSElt_inv hK, suzukiSElt_mul hK]
  simp [map_zero]
  
end NikolovSegal.Quasisimple.LargeField.SR
