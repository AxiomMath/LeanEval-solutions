module

public import LeanEval.FiveTransitive.LieDXOmega
public import LeanEval.FiveTransitive.LieDXEich

public section

/-! Orthogonal reflections in characteristic `2` and the membership of Eichler elements in `Ω`. -/

namespace CFSG.Applications.LeanEval.FiveTransitive.Siegel

open QuadraticMap
open scoped commutatorElement

section Refl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

theorem add_self_smul_eq_zero (h2 : (2 : K) = 0) (x : V) : x + x = 0 := by
  rw [← two_smul K x, h2, zero_smul]

/-- `y ↦ y + B(y,u) u`. -/
@[expose] noncomputable def reflMap (u : V) : V →ₗ[K] V :=
  LinearMap.id + ((polarBilin Q).flip u).smulRight u

theorem reflMap_apply (u y : V) : reflMap Q u y = y + polar Q y u • u := rfl

theorem polar_uu (h2 : (2 : K) = 0) {u : V} (hu : Q u = 1) : polar Q u u = 0 := by
  rw [polar_self, hu]; simpa using h2

theorem reflMap_sq (h2 : (2 : K) = 0) {u : V} (hu : Q u = 1) (y : V) :
    reflMap Q u (reflMap Q u y) = y := by
  rw [reflMap_apply, reflMap_apply, polar_add_left, polar_smul_left, polar_uu Q h2 hu, smul_zero, add_zero,
    add_assoc, add_self_smul_eq_zero h2, add_zero]

theorem Q_reflMap (h2 : (2 : K) = 0) {u : V} (hu : Q u = 1) (y : V) :
    Q (reflMap Q u y) = Q y := by
  rw [reflMap_apply, QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_right, hu]
  simp only [smul_eq_mul]
  have : polar Q y u * polar Q y u + polar Q y u * polar Q y u = 0 := by
    rw [← two_mul, h2, zero_mul]
  linear_combination this

/-- The reflection as a linear automorphism. -/
@[expose] noncomputable def refl (h2 : (2 : K) = 0) {u : V} (hu : Q u = 1) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinear (reflMap Q u) (reflMap Q u)
    (LinearMap.ext fun y => reflMap_sq Q h2 hu y) (LinearMap.ext fun y => reflMap_sq Q h2 hu y)

theorem refl_apply (h2 : (2 : K) = 0) {u : V} (hu : Q u = 1) (y : V) :
    refl Q h2 hu y = y + polar Q y u • u := rfl

theorem refl_inv (h2 : (2 : K) = 0) {u : V} (hu : Q u = 1) :
    (refl Q h2 hu)⁻¹ = refl Q h2 hu := by
  apply LinearEquiv.ext; intro y
  show (refl Q h2 hu).symm y = _
  rw [LinearEquiv.symm_apply_eq, refl_apply, refl_apply]
  exact (reflMap_sq Q h2 hu y).symm

theorem refl_mem_iso (h2 : (2 : K) = 0) {u : V} (hu : Q u = 1) : refl Q h2 hu ∈ isoQ Q :=
  fun y => Q_reflMap Q h2 hu y

theorem polar_iso {g : V ≃ₗ[K] V} (hg : g ∈ isoQ Q) (x y : V) : polar Q (g x) (g y) = polar Q x y := by
  show Q (g x + g y) - Q (g x) - Q (g y) = Q (x + y) - Q x - Q y
  rw [← map_add, hg, hg, hg]

theorem refl_conj (h2 : (2 : K) = 0) {u : V} (hu : Q u = 1) {g : V ≃ₗ[K] V} (hg : g ∈ isoQ Q)
    (hu' : Q (g u) = 1) : g * refl Q h2 hu * g⁻¹ = refl Q h2 hu' := by
  apply LinearEquiv.ext; intro y
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, refl_apply, refl_apply, map_add, map_smul]
  have : g (g⁻¹ y) = y := by simp
  rw [this]
  congr 2
  have h3 := polar_iso Q hg (g⁻¹ y) u
  rw [this] at h3
  exact h3.symm

theorem refl_mul_mem (h2 : (2 : K) = 0) {u : V} (hu : Q u = 1) {g : V ≃ₗ[K] V} (hg : g ∈ isoQ Q)
    (hu' : Q (g u) = 1) : refl Q h2 hu * refl Q h2 hu' ∈ ⁅isoQ Q, isoQ Q⁆ := by
  have h1 : ⁅refl Q h2 hu, g⁆ = refl Q h2 hu * refl Q h2 hu' := by
    rw [commutatorElement_def, refl_inv, ← refl_conj Q h2 hu hg hu']
    group
  rw [← h1]
  exact Subgroup.commutator_mem_commutator (refl_mem_iso Q h2 hu) hg

end Refl

end CFSG.Applications.LeanEval.FiveTransitive.Siegel

namespace CFSG.Applications.LeanEval.FiveTransitive.BX

open QuadraticMap Matrix CFSG.Applications.LeanEval.FiveTransitive.SL2
  CFSG.Applications.LeanEval.FiveTransitive.DX
open scoped commutatorElement

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W] {QW : QuadraticForm K W}

theorem polar_Wv (y : V2 K W) (v : W) : polar (Qabs QW) y (Wv v) = polar QW y.2.1 v := by
  simp [polar_Qabs, Wv]

theorem Lequiv_one_apply (ℓ : W ≃ₗ[K] W) (y : V2 K W) :
    (Lequiv 1 ℓ) y = (y.1, ℓ y.2.1, y.2.2) := by
  rw [Lequiv_apply, Lmap_apply, rmat_one]
  simp

theorem eich_tU_mem_omega (E : EichData QW) (h2 : (2 : K) = 0) (x : W) (hx1 : polar QW E.ξ x = 1)
    (hx2 : polar QW x E.e = 0) (c : K) :
    Lequiv 1 (E.eHom h2 (tU c)) ∈ ⁅isoV2 QW, isoV2 QW⁆ := by
  have hu : Qabs QW (Wv E.ξ : V2 K W) = 1 := by rw [Qabs_Wv, E.hξ]
  have hQ2 : ∀ v : V2 K W, Qabs QW v = Qv QW v := Qabs_apply QW
  let ce : V2 K W := c • Wv E.e
  let u1 : V2 K W := (![1, 0], x, ![QW x, 0])
  have hsing : Siegel.Sing (Qabs QW) ce u1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ2]; simp [ce, Qv, Wv, QuadraticMap.map_smul, E.he]
    · rw [hQ2]
      simp only [Qv, u1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      linear_combination (QW x) * h2
    · simp only [polar_Qabs, ce, u1, Wv, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_zero, polar_smul_left, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Pi.zero_apply, mul_zero, zero_mul, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero]
      rw [polar_comm, hx2]; simp
  have hgi : Siegel.TS hsing ∈ Siegel.isoQ (Qabs QW) := Siegel.TS_mem_isoQ hsing
  have p1 : polar (Qabs QW) (Wv E.ξ : V2 K W) u1 = 1 := by simp [polar_Qabs, u1, Wv, hx1]
  have p2 : polar (Qabs QW) (Wv E.ξ : V2 K W) ce = 0 := by simp [polar_Qabs, ce, Wv, E.hξe]
  have hgu : Siegel.TS hsing (Wv E.ξ) = Wv (E.ξ + c • E.e) := by
    rw [Siegel.TS_apply, Siegel.nl_apply, p1, p2, one_smul, zero_smul, sub_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [ce, Wv]
  have hu' : Qabs QW (Siegel.TS hsing (Wv E.ξ)) = 1 := by rw [hgi]; exact hu
  have hmem := Siegel.refl_mul_mem (Qabs QW) h2 hu hgi hu'
  rw [isoQ_Qabs] at hmem
  have hrefl : ∀ (v : W) (hv : Qabs QW (Wv v : V2 K W) = 1) (y : V2 K W),
      Siegel.refl (Qabs QW) h2 hv y = (y.1, y.2.1 + polar QW y.2.1 v • v, y.2.2) := by
    intro v hv y
    rw [Siegel.refl_apply, polar_Wv]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Wv]
  have heq : (Lequiv 1 (E.eHom h2 (tU c)) : V2 K W ≃ₗ[K] V2 K W) =
      Siegel.refl (Qabs QW) h2 hu * Siegel.refl (Qabs QW) h2 hu' := by
    apply LinearEquiv.ext; intro y
    have e2 : Siegel.refl (Qabs QW) h2 hu' y =
        (y.1, y.2.1 + polar QW y.2.1 (E.ξ + c • E.e) • (E.ξ + c • E.e), y.2.2) := by
      rw [Siegel.refl_apply, hgu, polar_Wv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Wv]
    rw [LinearEquiv.mul_apply, e2, hrefl E.ξ hu, Lequiv_one_apply, E.eHom_tU h2]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [polar_add_left, polar_smul_left, polar_add_right, polar_smul_right,
      EichData.polar_ξξ E h2, EichData.polar_eξ, smul_eq_mul, mul_zero, add_zero]
    have h3 : (2 : K) • (polar QW y.2.1 E.ξ • E.ξ) = 0 := by rw [h2, zero_smul]
    linear_combination (norm := module) (-1 : K) • h3
  rw [heq]
  exact hmem


/-- Swap the roles of `e` and `f`. -/
@[expose] def _root_.CFSG.Applications.LeanEval.FiveTransitive.DX.EichData.swap (E : EichData QW) :
    EichData QW where
  e := E.f
  f := E.e
  ξ := E.ξ
  he := E.hf
  hf := E.he
  hef := by rw [polar_comm]; exact E.hef
  hξe := E.hξf
  hξf := E.hξe
  hξ := E.hξ

theorem eHom_tL_eq (E : EichData QW) (h2 : (2 : K) = 0) (c : K) :
    E.eHom h2 (tL c) = E.swap.eHom h2 (tU c) := by
  apply LinearEquiv.ext; intro w
  rw [E.eHom_tL h2, E.swap.eHom_tU h2]
  show _ = w + (c * polar QW w E.ξ + c ^ 2 * polar QW w E.f) • E.f + (c * polar QW w E.f) • E.ξ
  module

theorem eich_tL_mem_omega (E : EichData QW) (h2 : (2 : K) = 0) (x : W) (hx1 : polar QW E.ξ x = 1)
    (hx2 : polar QW x E.f = 0) (c : K) :
    Lequiv 1 (E.eHom h2 (tL c)) ∈ ⁅isoV2 QW, isoV2 QW⁆ := by
  rw [eHom_tL_eq]
  exact eich_tU_mem_omega E.swap h2 x hx1 hx2 c

/-- Lift a Levi homomorphism to `V2`. -/
@[expose] noncomputable def liftHom (ψ : Matrix.SpecialLinearGroup (Fin 2) K →* (W ≃ₗ[K] W)) :
    Matrix.SpecialLinearGroup (Fin 2) K →* (V2 K W ≃ₗ[K] V2 K W) where
  toFun γ := Lequiv 1 (ψ γ)
  map_one' := by simp [Lequiv_one]
  map_mul' a b := by rw [Lequiv_mul, mul_one, map_mul]

theorem eich_mem_omega (E : EichData QW) (h2 : (2 : K) = 0) (x : W) (hx1 : polar QW E.ξ x = 1)
    (hx2 : polar QW x E.e = 0) (hx3 : polar QW x E.f = 0) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    liftHom (E.eHom h2) γ ∈ ⁅isoV2 QW, isoV2 QW⁆ :=
  SL2.image_mem_of_gens (liftHom (E.eHom h2)) _ (fun c => eich_tU_mem_omega E h2 x hx1 hx2 c)
    (fun c => eich_tL_mem_omega E h2 x hx1 hx3 c) γ

end CFSG.Applications.LeanEval.FiveTransitive.BX
