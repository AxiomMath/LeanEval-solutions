module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.Om.Param
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.Om.Geometry

/-!
# The Siegel Bruhat decomposition of the orthogonal group (node `wOm-bruhat`)

`g = u · l · r · u'` with `u, u' ∈ R⁺`, `l ∈ L`, `r ∈ R⁻` for every isometry `g`, provided `V₀ ≠ 0`
is nondegenerate (no Dickson parity obstruction).  Proof: `om_EL` gives an isotropic `Z`
opposite to `X^⊥` and to `g⁻¹X^⊥`; `om_param` gives `u' ∈ R⁺` with `u'Y = Z`
(so `(g u')Y ∩ X^⊥ = 0`), and again `u ∈ R⁺` with `uY = g u' Y`; then `u⁻¹ g u'` stabilises
`Y`, so lies in `P⁻ = L R⁻` (`om_stab`, `Pm_decomp`).
-/

public section

namespace NikolovSegal.Quasisimple.Width.Om

open Matrix CFSG.Open Module

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem polar_Qform (M₀ : Matrix κ κ K) (v w : OI m κ → K) :
    QuadraticMap.polar (Qform m M₀) v w = Pf M₀ v w := by
  simp only [QuadraticMap.polar, Qform_apply]
  rw [Qf_add]; ring

theorem Pf_comm (M₀ : Matrix κ κ K) (v w : OI m κ → K) : Pf M₀ v w = Pf M₀ w v := by
  have h : vz v ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ vz w) = vz w ⬝ᵥ ((M₀ + M₀ᵀ) *ᵥ vz v) := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      Matrix.mulVec_transpose,
      Matrix.mulVec_transpose, dotProduct_comm (vz v) (vz w ᵥ* M₀),
        dotProduct_comm (vz w) (vz v ᵥ* M₀),
      ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
    ring
  simp only [Pf, h]
  ring

section sing
variable (j : Fin m) (k : κ)
@[simp] theorem vx_sx : vx (Pi.single (Sum.inl (Sum.inl j)) (1:K) : OI m κ → K) = Pi.single j 1 :=
    by
  funext i; simp [vx, Pi.single_apply]
@[simp] theorem vy_sx : vy (Pi.single (Sum.inl (Sum.inl j)) (1:K) : OI m κ → K) = 0 := by
  funext i; simp [vy, Pi.single_apply]
@[simp] theorem vz_sx : vz (Pi.single (Sum.inl (Sum.inl j)) (1:K) : OI m κ → K) = 0 := by
  funext i; simp [vz, Pi.single_apply]
@[simp] theorem vx_sz : vx (Pi.single (Sum.inl (Sum.inr k)) (1:K) : OI m κ → K) = 0 := by
  funext i; simp [vx, Pi.single_apply]
@[simp] theorem vy_sz : vy (Pi.single (Sum.inl (Sum.inr k)) (1:K) : OI m κ → K) = 0 := by
  funext i; simp [vy, Pi.single_apply]
@[simp] theorem vz_sz : vz (Pi.single (Sum.inl (Sum.inr k)) (1:K) : OI m κ → K) = Pi.single k 1 :=
    by
  funext i; simp [vz, Pi.single_apply]
@[simp] theorem vx_sy : vx (Pi.single (Sum.inr j) (1:K) : OI m κ → K) = 0 := by
  funext i; simp [vx, Pi.single_apply]
@[simp] theorem vy_sy : vy (Pi.single (Sum.inr j) (1:K) : OI m κ → K) = Pi.single j 1 := by
  funext i; simp [vy, Pi.single_apply]
@[simp] theorem vz_sy : vz (Pi.single (Sum.inr j) (1:K) : OI m κ → K) = 0 := by
  funext i; simp [vz, Pi.single_apply]
end sing

theorem Qform_nondegenerate (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) :
    (QuadraticMap.polarBilin (Qform m M₀)).Nondegenerate := by
  have key : ∀ x : OI m κ → K, (∀ y, Pf M₀ x y = 0) → x = 0 := by
    intro x hx
    have hy : vy x = 0 := by
      funext j
      have := hx (Pi.single (Sum.inl (Sum.inl j)) 1)
      simpa [Pf] using this
    have hxx : vx x = 0 := by
      funext j
      have := hx (Pi.single (Sum.inr j) 1)
      simpa [Pf] using this
    have hz : vz x = 0 := by
      have h2 : (M₀ + M₀ᵀ)ᵀ *ᵥ vz x = 0 := by
        funext k
        have := hx (Pi.single (Sum.inl (Sum.inr k)) 1)
        simp [Pf, hy, hxx, Matrix.mulVec_single_one] at this
        rw [Matrix.mulVec_transpose]
        exact this
      have hdet : ((M₀ + M₀ᵀ)ᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
      exact Matrix.eq_zero_of_mulVec_eq_zero hdet h2
    funext i
    rcases i with (i | i) | i
    · exact congrFun hxx i
    · exact congrFun hz i
    · exact congrFun hy i
  constructor
  · intro x hx
    exact key x (fun y => by simpa [QuadraticMap.polarBilin_apply_apply, polar_Qform] using hx y)
  · intro x hx
    exact key x (fun y => by
      rw [Pf_comm]; simpa [QuadraticMap.polarBilin_apply_apply, polar_Qform] using hx y)

theorem Pf_OG (M₀ : Matrix κ κ K) {g : GL (OI m κ) K} (hg : g ∈ OG m M₀) (a b : OI m κ → K) :
    Pf M₀ ((g : Matrix (OI m κ) (OI m κ) K) *ᵥ a) ((g : Matrix (OI m κ) (OI m κ) K) *ᵥ b) =
      Pf M₀ a b := by
  have h1 := Qf_add M₀ ((g : Matrix (OI m κ) (OI m κ) K) *ᵥ a) ((g :
    Matrix (OI m κ) (OI m κ) K) *ᵥ b)
  have h2 := Qf_add M₀ a b
  rw [← Matrix.mulVec_add, hg, hg a, hg b] at h1
  linear_combination h2 - h1

theorem Pf_Xsp_left (M₀ : Matrix κ κ K) {z x : OI m κ → K} (hz : vy z = 0) (hx : x ∈ Xsp K m κ) :
    Pf M₀ z x = 0 := by
  rw [mem_Xsp] at hx
  simp [Pf, hz, hx.1, hx.2]

theorem finrank_Xsp : finrank K (Xsp K m κ) = m := by
  let E : Matrix (OI m κ) (Fin m) K := Matrix.of fun r j => if r = Sum.inl (Sum.inl j) then 1 else 0
  have hinj : Function.Injective (Matrix.mulVecLin E) := by
    intro a b hab
    funext j
    have := congrFun hab (Sum.inl (Sum.inl j))
    simpa [E, Matrix.mulVec, dotProduct, Matrix.mulVecLin_apply] using this
  have hr : LinearMap.range (Matrix.mulVecLin E) = Xsp K m κ := by
    ext v
    rw [LinearMap.mem_range, mem_Xsp]
    constructor
    · rintro ⟨w, rfl⟩
      constructor
      · funext k; simp [E, vz, Matrix.mulVec, dotProduct, Matrix.mulVecLin_apply]
      · funext k; simp [E, vy, Matrix.mulVec, dotProduct, Matrix.mulVecLin_apply]
    · rintro ⟨hz, hy⟩
      refine ⟨vx v, ?_⟩
      funext r
      rcases r with (i | k) | i
      · simp [E, vx, Matrix.mulVec, dotProduct, Matrix.mulVecLin_apply]
      · have := (congrFun hz k).symm
        simp only [vz] at this
        simpa [E, Matrix.mulVec, dotProduct, Matrix.mulVecLin_apply] using this
      · have := (congrFun hy i).symm
        simp only [vy] at this
        simpa [E, Matrix.mulVec, dotProduct, Matrix.mulVecLin_apply] using this
  rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

theorem om_exists_opposite (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) (hκ : Nonempty κ)
    {g : GL (OI m κ) K} (hg : g ∈ OG m M₀) :
    ∃ Z : Submodule K (OI m κ → K), (∀ z ∈ Z, Qf M₀ z = 0) ∧ finrank K Z = m ∧
      Z ⊓ Xperp K m κ = ⊥ ∧
      Z ⊓ (Xperp K m κ).comap (Matrix.mulVecLin (g : Matrix (OI m κ) (OI m κ) K)) = ⊥ := by
  have hgi : g⁻¹ ∈ OG m M₀ := (OG m M₀).inv_mem hg
  have hdim : 2 * m + 1 ≤ finrank K (OI m κ → K) := by
    rw [Module.finrank_fintype_fun_eq_card]
    have : 0 < Fintype.card κ := Fintype.card_pos_iff.2 hκ
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  set X₂ : Submodule K (OI m κ → K) := (Xsp K m κ).map
    (Matrix.mulVecLin (((g⁻¹ : GL (OI m κ) K)) : Matrix (OI m κ) (OI m κ) K)) with hX₂
  have hQ1 : ∀ x ∈ Xsp K m κ, Qform m M₀ x = 0 := by
    intro x hx; rw [mem_Xsp] at hx; simp [Qform_apply, Qf, hx.1, hx.2]
  have hQ2 : ∀ x ∈ X₂, Qform m M₀ x = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Qform_apply, Matrix.mulVecLin_apply, hgi, ← Qform_apply]
    exact hQ1 y hy
  have hd2 : finrank K X₂ = m := by
    have hinj : Function.Injective
        (Matrix.mulVecLin (((g⁻¹ : GL (OI m κ) K)) : Matrix (OI m κ) (OI m κ) K)) := by
      refine Function.LeftInverse.injective (g := Matrix.mulVecLin (g :
        Matrix (OI m κ) (OI m κ) K)) ?_
      intro v
      simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [hX₂, ← (Submodule.equivMapOfInjective _ hinj (Xsp K m κ)).finrank_eq, finrank_Xsp]
  obtain ⟨Z, hZ0, hZd, hZ1, hZ2⟩ := om_EL (Qform m M₀) (Qform_nondegenerate M₀ hnd) m hdim
    (Xsp K m κ) X₂ hQ1 hQ2 finrank_Xsp hd2
  refine ⟨Z, fun z hz => by rw [← Qform_apply]; exact hZ0 z hz, hZd, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro z ⟨hzZ, hzP⟩
    have hzP := mem_Xperp.1 hzP
    have := hZ1 z hzZ (fun x hx => by rw [polar_Qform]; exact Pf_Xsp_left M₀ hzP hx)
    simp [this]
  · rw [eq_bot_iff]
    rintro z ⟨hzZ, hzP⟩
    have hzP' : vy ((g : Matrix (OI m κ) (OI m κ) K) *ᵥ z) = 0 := by
      have := mem_Xperp.1 hzP
      simpa using this
    have := hZ2 z hzZ (by
      rintro _ ⟨y, hy, rfl⟩
      rw [polar_Qform, Matrix.mulVecLin_apply]
      have e := Pf_OG M₀ hg z (((g⁻¹ : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ y)
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at e
      rw [← e]
      exact Pf_Xsp_left M₀ hzP' hy)
    simp [this]

theorem om_bruhat (M₀ : Matrix κ κ K) (hnd : (M₀ + M₀ᵀ).det ≠ 0) (hκ : Nonempty κ)
    {g : GL (OI m κ) K} (hg : g ∈ OG m M₀) :
    ∃ u ∈ Rp m M₀, ∃ l ∈ Lg m M₀, ∃ r ∈ Rm m M₀, ∃ u' ∈ Rp m M₀, g = u * l * r * u' := by
  obtain ⟨Z, hZ0, hZd, hZ1, hZ2⟩ := om_exists_opposite M₀ hnd hκ hg
  obtain ⟨v, hv, hZv⟩ := om_param M₀ Z hZ0 hZd hZ1
  set W : Submodule K (OI m κ → K) := Z.map (Matrix.mulVecLin (g :
    Matrix (OI m κ) (OI m κ) K)) with hW
  have hginj : Function.Injective (Matrix.mulVecLin (g : Matrix (OI m κ) (OI m κ) K)) := by
    refine Function.LeftInverse.injective (g := Matrix.mulVecLin (((g⁻¹ : GL (OI m κ) K)) :
      Matrix (OI m κ) (OI m κ) K)) ?_
    intro x
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  have hW0 : ∀ w ∈ W, Qf M₀ w = 0 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Matrix.mulVecLin_apply, hg]; exact hZ0 z hz
  have hWd : finrank K W = m := by
    rw [hW, ← (Submodule.equivMapOfInjective _ hginj Z).finrank_eq, hZd]
  have hW1 : W ⊓ Xperp K m κ = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨z, hz, rfl⟩, hzP⟩
    have : z ∈ Z ⊓ (Xperp K m κ).comap (Matrix.mulVecLin (g : Matrix (OI m κ) (OI m κ) K)) :=
      ⟨hz, hzP⟩
    rw [hZ2] at this
    have hz0 : z = 0 := this
    simp [hz0]
  obtain ⟨u, hu, hWu⟩ := om_param M₀ W hW0 hWd hW1
  have hh : (u⁻¹ * g * v) ∈ OG m M₀ :=
    (OG m M₀).mul_mem ((OG m M₀).mul_mem ((OG m M₀).inv_mem hu.1) hg) hv.1
  have hY : ∀ y ∈ Ysp K m κ, ((u⁻¹ * g * v : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ y
      ∈ Ysp K m κ := by
    intro y hy
    have h1 : (v : Matrix (OI m κ) (OI m κ) K) *ᵥ y ∈ Z := by
      rw [hZv]; exact ⟨y, hy, rfl⟩
    have h2 : (g : Matrix (OI m κ) (OI m κ) K) *ᵥ ((v : Matrix (OI m κ) (OI m κ) K) *ᵥ y) ∈ W :=
      ⟨_, h1, rfl⟩
    rw [hWu] at h2
    obtain ⟨y₀, hy₀, e⟩ := h2
    simp only [Matrix.mulVecLin_apply] at e
    have : ((u⁻¹ * g * v : GL (OI m κ) K) : Matrix (OI m κ) (OI m κ) K) *ᵥ y = y₀ := by
      rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← e, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [this]; exact hy₀
  obtain ⟨l, hl, r, hr, hlr⟩ := Pm_decomp M₀ (om_stab M₀ hh hY)
  refine ⟨u, hu, l, hl, r, hr, v⁻¹, (Rp m M₀).inv_mem hv, ?_⟩
  have : u⁻¹ * g * v = l * r := hlr
  calc g = u * (u⁻¹ * g * v) * v⁻¹ := by group
    _ = u * (l * r) * v⁻¹ := by rw [this]
    _ = u * l * r * v⁻¹ := by group

end NikolovSegal.Quasisimple.Width.Om
