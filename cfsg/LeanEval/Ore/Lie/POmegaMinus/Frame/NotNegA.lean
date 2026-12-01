module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.NotNegCalc
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.PivotTrans

/-!
# Step A of the pivot avoidance for `G = −1`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem act_eichGL_inv (b c : K) (e w : Idx m → K) (he : Q m K b c e = 0) (hew : Bf b c e w = 0)
    (x : Idx m → K) : act (eichGL b c e w he hew)⁻¹ x = eichFun b c e (-w) x := by
  unfold act eichGL
  exact LinearMap.toMatrix'_mulVec (eichLin b c e (-w)) x

/-- "type S": the Schur complement at the pivot would be `−1`. -/
@[expose] def TypeS (b c : K) (g : GL (Idx (m + 1)) K) : Prop :=
  ∀ v : Idx (m + 1) → K, IsW v →
    strip (act g v) = -v + (act g v (.inl 0)) • strip (act g (E0 m))

/-- the `F₀`-coordinate of `g v` in type S. -/
theorem typeS_f (b c : K) {g : GL (Idx (m + 1)) K} (hI : g ∈ IsoG (Q (m + 1) K b c))
    (hp : act g (E0 m) (.inl 0) = 1) (hS : TypeS b c g) {v : Idx (m + 1) → K} (hv : IsW v) :
    act g v (.inr (.inl 0)) = Bf b c v (strip (act g (E0 m))) -
      act g v (.inl 0) * Q (m + 1) K b c (strip (act g (E0 m))) := by
  set X := act g (E0 m) with hX
  set a := strip X with ha
  have hXq : Q (m + 1) K b c X = 0 := by rw [hX, Q_act_of_mem b c hI, Q_E0]
  have hXf : X (.inr (.inl 0)) = - Q (m + 1) K b c a := by
    have := Q_strip b c X
    rw [hXq, hp, one_mul] at this
    linear_combination -this
  have hB := Bf_act_of_mem (b := b) (c := c) hI v (E0 m)
  rw [Bf_E0_right, hv.2] at hB
  rw [← hX, Bf_decomp, hp, hXf, hS v hv, ← ha, Bf_add_left, Bf_smul_left, Bf_self,
    Bf_neg_left'] at hB
  linear_combination hB


/-- the vector `act g v` for `v ∈ W` in type S, in coordinates. -/
theorem typeS_act (b c : K) {g : GL (Idx (m + 1)) K} (hI : g ∈ IsoG (Q (m + 1) K b c))
    (hp : act g (E0 m) (.inl 0) = 1) (hS : TypeS b c g) {v : Idx (m + 1) → K} (hv : IsW v) :
    act g v = (act g v (.inl 0)) • E0 m +
      (Bf b c v (strip (act g (E0 m))) - act g v (.inl 0) * Q (m + 1) K b c (strip (act g (E0 m)))) •
        F0 m + (-v + (act g v (.inl 0)) • strip (act g (E0 m))) := by
  have h := decomp (act g v)
  rw [hS v hv, typeS_f b c hI hp hS hv] at h
  exact h

theorem typeS_E0 (b c : K) {g : GL (Idx (m + 1)) K} (hI : g ∈ IsoG (Q (m + 1) K b c))
    (hp : act g (E0 m) (.inl 0) = 1) :
    act g (E0 m) = (1 : K) • E0 m + (- Q (m + 1) K b c (strip (act g (E0 m)))) • F0 m +
      strip (act g (E0 m)) := by
  have hXq : Q (m + 1) K b c (act g (E0 m)) = 0 := by rw [Q_act_of_mem b c hI, Q_E0]
  have h := Q_strip b c (act g (E0 m))
  rw [hXq, hp, one_mul] at h
  have hf : act g (E0 m) (.inr (.inl 0)) = - Q (m + 1) K b c (strip (act g (E0 m))) := by
    linear_combination -h
  have hd := decomp (act g (E0 m))
  rw [hp, hf] at hd
  exact hd


theorem stepA [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    {g r : GL (Idx (m + 1)) K} (hI : g ∈ IsoG (Q (m + 1) K b c))
    (hp : act g (E0 m) (.inl 0) = 1) (hS : TypeS b c g)
    {w : Idx (m + 1) → K} (hw : IsW w)
    (hr : ∀ x, act r x = eichFun b c (E0 m) w x)
    (hri : ∀ x, act r⁻¹ x = eichFun b c (E0 m) (-w) x)
    (hwa : Bf b c (strip (act g (E0 m))) w =
      Q (m + 1) K b c (strip (act g (E0 m))) * Q (m + 1) K b c w)
    (hind : ∀ s t : K, s • strip (act g (E0 m)) + t • w = 0 → s = 0 ∧ t = 0) :
    act (r * g * r⁻¹) (E0 m) (.inl 0) = 1 ∧ ¬ TypeS b c (r * g * r⁻¹) := by
  set X := act g (E0 m) with hX
  set a := strip X with ha
  set q := Q (m + 1) K b c a with hq
  have haW : IsW a := IsW.strip X
  have hXd : X = (1 : K) • E0 m + (-q) • F0 m + a := typeS_E0 b c hI hp
  have hBw : ∀ y : Idx (m + 1) → K, Bf b c y w = Bf b c (strip y) w := fun y => by
    rw [Bf_comm, Bf_W_left b c hw, Bf_comm]
  have hrE : act r⁻¹ (E0 m) = E0 m := by
    rw [hri, eichFun_E0_apply]
    have : Bf b c (E0 m) (-w) = 0 := by
      rw [Bf_neg_right, Bf_E0_W b c hw, neg_zero]
    rw [this, E0_f]; simp
  have hg2E0 : act (r * g * r⁻¹) (E0 m) = act r X := by rw [act_mul, act_mul, hrE]
  have hrX : act r X = X + (-q) • w - Bf b c a w • E0 m - (Q (m + 1) K b c w * (-q)) • E0 m := by
    rw [hr, eichFun_E0_apply, hBw X]
    have hXf : X (.inr (.inl 0)) = -q := by rw [hXd]; exact comb_f _ _ haW
    rw [hXf]
  have hpiv : act (r * g * r⁻¹) (E0 m) (.inl 0) = 1 := by
    rw [hg2E0, hrX]
    have h1 : X (.inl 0) = 1 := hp
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, hw.1, E0_e]
    rw [hwa]; ring
  refine ⟨hpiv, fun hT => ?_⟩
  -- the strip of the image of `E₀`
  have hsE : strip (act (r * g * r⁻¹) (E0 m)) = a + (-q) • w := by
    rw [hg2E0, hrX, strip_sub, strip_sub, strip_add, strip_smul, strip_smul, strip_smul,
      strip_of_isW hw, strip_E0]
    simp only [smul_zero, sub_zero, ← ha]
  have hkey : ∀ v : Idx (m + 1) → K, IsW v →
      Bf b c v (Q (m + 1) K b c w • a - w) = 0 := by
    intro v hv
    set e := act g v (.inl 0) with he
    set γ := Bf b c v w with hγ
    have hvd := typeS_act b c hI hp hS hv
    rw [← hX, ← ha, ← hq, ← he] at hvd
    have hy1 : act r⁻¹ v = v + γ • E0 m := by
      rw [hri, eichFun_E0_apply, hv.2, Bf_neg_right]
      module
    have hYd : act g (act r⁻¹ v) = (e + γ) • E0 m +
        (Bf b c v a - e * q - γ * q) • F0 m + (-v + (e + γ) • a) := by
      rw [hy1, act_add, act_smul, hvd, ← hX, hXd]
      module
    have huW : IsW (-v + (e + γ) • a) := (hv.neg).add (haW.smul _)
    set ε := e + γ with hε
    set φ := Bf b c v a - e * q - γ * q with hφ
    have hg2v : act (r * g * r⁻¹) v = act r (act g (act r⁻¹ v)) := by rw [act_mul, act_mul]
    have hYe : act g (act r⁻¹ v) (.inl 0) = ε := by rw [hYd]; exact comb_e _ _ huW
    have hYf : act g (act r⁻¹ v) (.inr (.inl 0)) = φ := by rw [hYd]; exact comb_f _ _ huW
    have hYs : strip (act g (act r⁻¹ v)) = -v + ε • a := by rw [hYd]; exact comb_strip _ _ huW
    have hBY : Bf b c (act g (act r⁻¹ v)) w = -γ + ε * Bf b c a w := by
      rw [hBw, hYs, Bf_add_left, Bf_neg_left', Bf_smul_left]
    have hE2 : act (r * g * r⁻¹) v (.inl 0) = ε - (-γ + ε * Bf b c a w) - Q (m + 1) K b c w * φ := by
      rw [hg2v, hr, eichFun_E0_apply]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hYe, hYf, hBY, hw.1, E0_e]
      ring
    have hSs : strip (act (r * g * r⁻¹) v) = -v + ε • a + φ • w := by
      rw [hg2v, hr, eichFun_E0_apply, hYf, strip_sub, strip_sub, strip_add, strip_smul, strip_smul,
        strip_smul, strip_of_isW hw, strip_E0, hYs]
      simp
    have hT' := hT v hv
    rw [hSs, hE2, hsE] at hT'
    set E2 := ε - (-γ + ε * Bf b c a w) - Q (m + 1) K b c w * φ with hE2d
    have h3 : (ε - E2) • a + (φ + q * E2) • w = 0 := by
      linear_combination (norm := module) hT'
    have h4 := (hind _ _ h3).1
    rw [Bf_sub_right, Bf_smul_right]
    have : ε - E2 = Q (m + 1) K b c w * Bf b c v a - γ := by
      rw [hE2d]
      linear_combination ε * hwa + Q (m + 1) K b c w * hφ + (Q (m + 1) K b c w * q) * hε
    rw [← hγ]
    linear_combination h4 - this
  have hz : IsW (Q (m + 1) K b c w • a - w) := by
    rw [sub_eq_add_neg]; exact (haW.smul _).add hw.neg
  by_cases hz0 : Q (m + 1) K b c w • a - w = 0
  · have h5 : Q (m + 1) K b c w • a + (-1 : K) • w = 0 := by
      rw [← hz0]; module
    have := (hind _ _ h5).2
    exact one_ne_zero (by linear_combination -this)
  · obtain ⟨w', hw', hB⟩ := exists_W_dual b c hbc _ hz hz0
    exact hB (by rw [Bf_comm]; exact hkey w' hw')

end CFSG.LeanEval.Ore.OmegaMinus
