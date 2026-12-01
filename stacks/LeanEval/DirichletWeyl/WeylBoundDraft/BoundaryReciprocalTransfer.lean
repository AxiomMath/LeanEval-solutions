module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BoundaryReciprocalTransfer

lemma bound (F : ℝ→ℂ) {M D H : ℝ} (hM : 1≤M) (hD : 1≤D) (hH : 1≤H)
    (hnz : ∀ x : ℝ, 0<x → x≤1 → F x≠0)
    (hs : ∀ x : ℝ, 0<x → x≤1 → ‖(F x)⁻¹‖≤M*x^(-(3/4:ℝ))*H)
    (hd : ∀ x : ℝ, 0<x → x≤1 → ‖F x-F 0‖≤D*x*H^2) :
    ‖(F 0)⁻¹‖≤16*M^4*D^3*H^10 := by
  have hMp : 0<M := by linarith
  have hDp : 0<D := by linarith
  have hHp : 0<H := by linarith
  let y : ℝ := (2*M*D*H^3)⁻¹
  have hyp : 0<y := by dsimp [y]; positivity
  have hy1 : y≤1 := by
    apply inv_le_one_of_one_le₀
    calc
      1 ≤ M*D*H^3 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hD) (one_le_pow₀ hH)
      _ ≤ 2*M*D*H^3 := by nlinarith [mul_pos (mul_pos hMp hDp) (pow_pos hHp 3)]
  have hx : 0<y^4 := pow_pos hyp 4
  have hx1 : y^4≤1 := pow_le_one₀ hyp.le hy1
  let B : ℝ := M*(y^3)⁻¹*H
  have hBp : 0<B := by dsimp [B]; positivity
  have he : (y^4)^(-(3/4:ℝ))=(y^3)⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hyp.le]
    norm_num
  have hs' : ‖F (y^4)‖⁻¹≤B := by simpa only [norm_inv,he] using hs (y^4) hx hx1
  have hFp : 0<‖F (y^4)‖ := norm_pos_iff.mpr (hnz _ hx hx1)
  have hi : 1≤‖F (y^4)‖*B := by simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hFp).mp hs'
  have hn : ‖F (y^4)‖≤‖F 0‖+D*y^4*H^2 := by
    calc
      _ = ‖F 0+(F (y^4)-F 0)‖ := by congr 1; abel
      _ ≤ ‖F 0‖+‖F (y^4)-F 0‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact hd _ hx hx1
  have hc : (D*y^4*H^2)*B=1/2 := by
    dsimp [B,y]
    field_simp
  have hlow : 1/2≤‖F 0‖*B := by nlinarith [mul_le_mul_of_nonneg_right hn hBp.le]
  have h0 : 0<‖F 0‖ := by nlinarith [norm_nonneg (F 0)]
  have hres : ‖(F 0)⁻¹‖≤2*B := by
    rw [norm_inv,inv_le_iff_one_le_mul₀ h0]
    nlinarith
  convert hres using 1
  dsimp [B,y]
  field_simp
  ring

end DirichletWeylBound.BoundaryReciprocalTransfer
