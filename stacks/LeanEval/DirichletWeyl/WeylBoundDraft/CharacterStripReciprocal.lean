module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterBoundaryReciprocal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CharacterStripReciprocal
open Complex

lemma transfer (F : ℝ→ℂ) {M D K : ℝ} (hM : 1≤M) (hD : 1≤D) (hK : 1≤K)
    (hnz : ∀ x : ℝ, 0≤x → x≤1 → F x≠0) (hzero : ‖(F 0)⁻¹‖≤K)
    (hs : ∀ x : ℝ, 0<x → x≤1 → ‖(F x)⁻¹‖≤M*x^(-(3/4:ℝ)))
    (hd : ∀ x : ℝ, 0≤x → x≤1 → ‖F x-F 0‖≤D*x) :
    ∀ x : ℝ, 0≤x → x≤1 → ‖(F x)⁻¹‖≤2*M*D*K := by
  have hMp : 0<M := by linarith
  have hDp : 0<D := by linarith
  have hKp : 0<K := by linarith
  let δ : ℝ := (2*D*K)⁻¹
  have hδ : 0<δ := by dsimp [δ]; positivity
  intro x hx hx1
  by_cases hsmall : x≤δ
  · have h0 : 0<‖F 0‖ := norm_pos_iff.mpr (hnz 0 (by norm_num) (by norm_num))
    have hi : 1≤K*‖F 0‖ := (inv_le_iff_one_le_mul₀ h0).mp (by simpa only [norm_inv] using hzero)
    have hh : ‖F 0‖≤‖F x‖+D*x := by
      calc
        _ = ‖F x-(F x-F 0)‖ := by congr 1; abel
        _ ≤ ‖F x‖+‖F x-F 0‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact hd x hx hx1
    have hdx : D*x*K≤1/2 := by
      calc
        _ ≤ D*δ*K := by gcongr
        _ = _ := by dsimp [δ]; field_simp
    have hlow : 1/2≤K*‖F x‖ := by nlinarith [mul_le_mul_of_nonneg_left hh hKp.le]
    have hfx : 0<‖F x‖ := norm_pos_iff.mpr (hnz x hx hx1)
    have hb : ‖(F x)⁻¹‖≤2*K := by
      rw [norm_inv,inv_le_iff_one_le_mul₀ hfx]
      nlinarith
    exact hb.trans (by nlinarith [one_le_mul_of_one_le_of_one_le hM hD])
  · have hδx : δ≤x := (lt_of_not_ge hsmall).le
    have hxp : 0<x := lt_of_lt_of_le hδ hδx
    have hr : x^(-(3/4:ℝ))≤x⁻¹ := by
      simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_ge hxp hx1 (by norm_num : (-1:ℝ)≤-(3/4:ℝ))
    calc
      _ ≤ M*x^(-(3/4:ℝ)) := hs x hxp hx1
      _ ≤ M*x⁻¹ := by gcongr
      _ ≤ M*δ⁻¹ := by gcongr
      _ = _ := by dsimp [δ]; rw [inv_inv]; ring

lemma exists_bound (q : ℕ+) (χ : DirichletCharacter ℂ q) : ∃ C : ℝ, 1≤C ∧
    ∀ x t : ℝ, 0≤x → x≤1 → 1≤|t| →
      ‖(χ.LFunction (1+(x:ℂ)+I*(t:ℂ)))⁻¹‖≤C*(1+|t|)^13 := by
  obtain ⟨M,hM,hm⟩ := CharacterHorizontalReciprocal.exists_bound q χ
  obtain ⟨D,hD,hd⟩ := PeriodicLHorizontal.exists_bound q χ
  obtain ⟨K,hK,hk⟩ := CharacterBoundaryReciprocal.exists_bound q χ
  refine ⟨2*M*D*K,?_,?_⟩
  · have hh := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hD) hK
    nlinarith
  · intro x t hx hx1 ht
    let H : ℝ := 1+|t|
    have hH : 1≤H := by dsimp [H]; linarith [abs_nonneg t]
    have hnz (u : ℝ) (hu : 0≤u) (hu1 : u≤1) : χ.LFunction (1+(u:ℂ)+I*(t:ℂ))≠0 := by
      apply χ.LFunction_ne_zero_of_one_le_re
      · right; intro he
        have hi := congrArg Complex.im he
        simp at hi
        norm_num [hi] at ht
      · simp; linarith
    have hh := transfer (fun u=>χ.LFunction (1+(u:ℂ)+I*(t:ℂ)))
      (one_le_mul_of_one_le_of_one_le hM hH)
      (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hH : 1≤H^2))
      (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hH : 1≤H^10)) hnz
      (by simpa only [ofReal_zero,add_zero] using hk t ht)
      (fun u hu hu1=>by simpa only [mul_right_comm] using hm u t hu hu1 ht)
      (fun u hu hu1=>by simpa only [ofReal_zero,add_zero,DirichletCharacter.LFunction,mul_right_comm] using hd u t hu hu1 ht)
      x hx hx1
    convert hh using 1; dsimp [H]; ring

end DirichletWeylBound.CharacterStripReciprocal
