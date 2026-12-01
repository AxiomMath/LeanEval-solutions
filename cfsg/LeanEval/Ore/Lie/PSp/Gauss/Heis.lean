module

public import LeanEval.Ore.Lie.PSp.Gauss.Split

/-!
# The Heisenberg map attached to a hyperbolic pair, and the Schur complement

For an isometry `h` and a pair `(v,w)` with `ω v w = 1 = ω (h v) w`, put `c = hypProj (h v)`
(the `⟨v,w⟩^⊥`-component of `h v`) and
`N z = ω z w • (h v - v) + ω z c • w`.  Then `N ∘ N = 0`, `X = 1 + N` is an isometry with
`X v = h v`, `X w = w`, `X q = q + ω q c • w` for `q ∈ Q = ⟨v,w⟩^⊥`, and `X⁻¹ = 1 - N`.
`G = X⁻¹ h` is an isometry fixing `v`; hence on `Q`: `G q = ω (G q) w • v + schur q`, and
`G w = ω (G w) w • v + w + hypProj (G w)`.  `schur : Q → Q` is an isometry (the Schur complement).
-/

public section

namespace CFSG.LeanEval.Ore.PSpGauss

open Module
open LinearMap (BilinForm)

variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `Q`-component of `h v`. -/
@[expose] def heisC (ω : BilinForm K V) (h : V →ₗ[K] V) (v w : V) : V := hypProj ω v w (h v)

/-- the nilpotent part `N` -/
@[expose] def heisN (ω : BilinForm K V) (h : V →ₗ[K] V) (v w : V) : V →ₗ[K] V :=
  (ω.flip w).smulRight (h v - v) + (ω.flip (heisC ω h v w)).smulRight w

/-- `G = (1 - N) ∘ h` -/
@[expose] def heisG (ω : BilinForm K V) (h : V →ₗ[K] V) (v w : V) : V →ₗ[K] V :=
  (LinearMap.id - heisN ω h v w) ∘ₗ h

section
variable {ω : BilinForm K V} {h : V →ₗ[K] V} {v w : V}

lemma heisN_apply (z : V) :
    heisN ω h v w z = ω z w • (h v - v) + ω z (heisC ω h v w) • w := by
  simp [heisN]

lemma heisC_mem (hω : ω.IsAlt) (hvw : ω v w = 1) : heisC ω h v w ∈ hypQ ω v w :=
  hypProj_mem hω hvw _

lemma heisA_eq (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1) :
    h v - v = heisC ω h v w - ω (h v) v • w := by
  unfold heisC; rw [hypProj_apply, hhv]; module

lemma hypProj_w (hω : ω.IsAlt) (hvw : ω v w = 1) : hypProj ω v w w = 0 := by
  rw [hypProj_apply, hω w, alt_swap hω w v, hvw]; simp

lemma heisN_sq (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1) (z : V) :
    heisN ω h v w (heisN ω h v w z) = 0 := by
  have hc := heisC_mem (h := h) hω hvw
  rw [mem_hypQ] at hc
  obtain ⟨hvc, hwc⟩ := hc
  have hcw : ω (heisC ω h v w) w = 0 := by rw [alt_swap hω, hwc]; simp
  have hcc := hω (heisC ω h v w)
  have hww := hω w
  have hvv := hω v
  have hwv : ω w v = -1 := by rw [alt_swap hω, hvw]
  have hA := heisA_eq hω hvw hhv
  simp only [heisN_apply, hA]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hcw, hwc, hcc, hww]
  simp

/-- `X = 1 + N` preserves `ω`. -/
lemma heisX_isometry (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1) (z z' : V) :
    ω (z + heisN ω h v w z) (z' + heisN ω h v w z') = ω z z' := by
  have hc := heisC_mem (h := h) hω hvw
  rw [mem_hypQ] at hc
  obtain ⟨hvc, hwc⟩ := hc
  have hcw : ω (heisC ω h v w) w = 0 := by rw [alt_swap hω, hwc]; simp
  have hcc := hω (heisC ω h v w)
  have hww := hω w
  have hvv := hω v
  have hwv : ω w v = -1 := by rw [alt_swap hω, hvw]
  have hA := heisA_eq hω hvw hhv
  simp only [heisN_apply, hA]
  have e1 : ω (heisC ω h v w) z' = - ω z' (heisC ω h v w) := alt_swap hω _ _
  have e2 : ω w z' = - ω z' w := alt_swap hω _ _
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, hcw, hwc, hcc, hww]
  ring

/-- `X⁻¹ = 1 - N` preserves `ω`. -/
lemma heisXinv_isometry (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1) (z z' : V) :
    ω (z - heisN ω h v w z) (z' - heisN ω h v w z') = ω z z' := by
  have hc := heisC_mem (h := h) hω hvw
  rw [mem_hypQ] at hc
  obtain ⟨hvc, hwc⟩ := hc
  have hcw : ω (heisC ω h v w) w = 0 := by rw [alt_swap hω, hwc]; simp
  have hcc := hω (heisC ω h v w)
  have hww := hω w
  have hvv := hω v
  have hwv : ω w v = -1 := by rw [alt_swap hω, hvw]
  have hA := heisA_eq hω hvw hhv
  simp only [heisN_apply, hA]
  have e1 : ω (heisC ω h v w) z' = - ω z' (heisC ω h v w) := alt_swap hω _ _
  have e2 : ω w z' = - ω z' w := alt_swap hω _ _
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e1, e2, hcw, hwc, hcc, hww]
  ring

lemma heisN_v (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1) :
    v + heisN ω h v w v = h v := by
  have hc := heisC_mem (h := h) hω hvw
  rw [mem_hypQ] at hc
  obtain ⟨hvc, hwc⟩ := hc
  have hcw : ω (heisC ω h v w) w = 0 := by rw [alt_swap hω, hwc]; simp
  have hcc := hω (heisC ω h v w)
  have hww := hω w
  have hvv := hω v
  have hwv : ω w v = -1 := by rw [alt_swap hω, hvw]
  have hA := heisA_eq hω hvw hhv
  rw [heisN_apply, hvw, hvc]; simp

lemma heisN_w (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1) :
    heisN ω h v w w = 0 := by
  have hc := heisC_mem (h := h) hω hvw
  rw [mem_hypQ] at hc
  obtain ⟨hvc, hwc⟩ := hc
  have hcw : ω (heisC ω h v w) w = 0 := by rw [alt_swap hω, hwc]; simp
  have hcc := hω (heisC ω h v w)
  have hww := hω w
  have hvv := hω v
  have hwv : ω w v = -1 := by rw [alt_swap hω, hvw]
  have hA := heisA_eq hω hvw hhv
  rw [heisN_apply, hww, hwc]; simp

lemma heisN_of_mem (hω : ω.IsAlt) {q : V} (hq : q ∈ hypQ ω v w) :
    heisN ω h v w q = ω q (heisC ω h v w) • w := by
  rw [mem_hypQ] at hq
  rw [heisN_apply, alt_swap hω q w, hq.2]; simp

lemma heisG_v (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1) :
    heisG ω h v w v = v := by
  have hc := heisC_mem (h := h) hω hvw
  rw [mem_hypQ] at hc
  obtain ⟨hvc, hwc⟩ := hc
  have hcw : ω (heisC ω h v w) w = 0 := by rw [alt_swap hω, hwc]; simp
  have hcc := hω (heisC ω h v w)
  have hww := hω w
  have hvv := hω v
  have hwv : ω w v = -1 := by rw [alt_swap hω, hvw]
  have hA := heisA_eq hω hvw hhv
  have h1 : ω (h v) (heisC ω h v w) = 0 := by
    have : h v = (v + heisC ω h v w) - ω (h v) v • w := by
      have := heisA_eq hω hvw hhv
      rw [sub_eq_iff_eq_add] at this
      obtain ⟨β, hβ⟩ : ∃ β, β = ω (h v) v := ⟨_, rfl⟩
      rw [← hβ] at this ⊢
      rw [this]; abel
    conv_lhs => rw [this]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvc, hcc, hwc]
    simp [hvc, hcc, hwc]
  simp only [heisG, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, heisN_apply, hA.symm, hhv, h1]
  simp

lemma heisG_isometry (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1)
    (hh : ∀ x y, ω (h x) (h y) = ω x y) (z z' : V) :
    ω (heisG ω h v w z) (heisG ω h v w z') = ω z z' := by
  simp only [heisG, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [← hh z z']
  exact heisXinv_isometry hω hvw hhv (h z) (h z')

lemma heisG_omega_v (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1)
    (hh : ∀ x y, ω (h x) (h y) = ω x y) {q : V} (hq : q ∈ hypQ ω v w) :
    ω (heisG ω h v w q) v = 0 := by
  have := heisG_isometry hω hvw hhv hh q v
  rw [heisG_v hω hvw hhv] at this
  rw [this, alt_swap hω]
  rw [mem_hypQ] at hq
  rw [hq.1]; simp

/-- shape of `G` on `Q`: no `w`-component. -/
lemma heisG_of_mem (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1)
    (hh : ∀ x y, ω (h x) (h y) = ω x y) {q : V} (hq : q ∈ hypQ ω v w) :
    heisG ω h v w q = ω (heisG ω h v w q) w • v + hypProj ω v w (heisG ω h v w q) := by
  have h0 := heisG_omega_v hω hvw hhv hh hq
  have := decomp hω hvw (heisG ω h v w q)
  rw [h0] at this
  simpa using this

/-- shape of `G` on `w`: coefficient `1` of `w`. -/
lemma heisG_w (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1)
    (hh : ∀ x y, ω (h x) (h y) = ω x y) :
    heisG ω h v w w = ω (heisG ω h v w w) w • v + w + hypProj ω v w (heisG ω h v w w) := by
  have h0 : ω (heisG ω h v w w) v = -1 := by
    have := heisG_isometry hω hvw hhv hh w v
    rw [heisG_v hω hvw hhv] at this
    rw [this]; simp [alt_swap hω w v, hvw]
  have := decomp hω hvw (heisG ω h v w w)
  rw [h0] at this
  rw [add_assoc]
  conv_lhs => rw [this]
  module

/-- The Schur complement `Q → Q`, `q ↦ hypProj (G q)`. -/
@[expose] def schur (hω : ω.IsAlt) (hvw : ω v w = 1) (h : V →ₗ[K] V) :
    hypQ ω v w →ₗ[K] hypQ ω v w :=
  ((hypProj ω v w ∘ₗ heisG ω h v w) ∘ₗ (hypQ ω v w).subtype).codRestrict (hypQ ω v w)
    (fun q => hypProj_mem hω hvw _)

lemma schur_coe (hω : ω.IsAlt) (hvw : ω v w = 1) (q : hypQ ω v w) :
    (schur hω hvw h q : V) = hypProj ω v w (heisG ω h v w q) := rfl

lemma schur_isometry (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1)
    (hh : ∀ x y, ω (h x) (h y) = ω x y) (q q' : hypQ ω v w) :
    ω (schur hω hvw h q) (schur hω hvw h q') = ω q q' := by
  have e1 := heisG_of_mem hω hvw hhv hh q.2
  have e2 := heisG_of_mem hω hvw hhv hh q'.2
  rw [← schur_coe hω hvw (h := h) q] at e1
  rw [← schur_coe hω hvw (h := h) q'] at e2
  have i := heisG_isometry hω hvw hhv hh q q'
  have z1 := heisG_omega_v hω hvw hhv hh q.2
  have z2 := heisG_omega_v hω hvw hhv hh q'.2
  have z3 : ω v (heisG ω h v w q') = 0 := by rw [alt_swap hω, z2]; simp
  have hvv := hω v
  have s1 := ((mem_hypQ).1 (schur hω hvw h q).2).1
  have s2 := ((mem_hypQ).1 (schur hω hvw h q').2).1
  have s3 : ω (schur hω hvw h q : V) v = 0 := by rw [alt_swap hω, s1]; simp
  rw [e1, e2] at i
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvv, s1, s2, s3] at i
  simpa using i

/-- `G q = (coefficient) • v + schur q` for `q ∈ Q`. -/
lemma heisG_eq (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1)
    (hh : ∀ x y, ω (h x) (h y) = ω x y) (q : hypQ ω v w) :
    heisG ω h v w q = ω (heisG ω h v w q) w • v + (schur hω hvw h q : V) := by
  have := heisG_of_mem hω hvw hhv hh q.2
  rw [schur_coe]
  exact this

/-- the key non-vanishing: `(schur + 1) x ≠ 0` as soon as `h x + x ∉ span {h v, w}`. -/
lemma schur_add_ne (hω : ω.IsAlt) (hvw : ω v w = 1) (hhv : ω (h v) w = 1)
    {x : V} (hx : x ∈ hypQ ω v w) (hy : h x + x ∉ Submodule.span K {h v, w}) :
    schur hω hvw h ⟨x, hx⟩ ≠ -⟨x, hx⟩ := by
  intro heq
  have heq' : hypProj ω v w (heisG ω h v w x) = -x := by
    have := congrArg Subtype.val heq
    simpa [schur_coe] using this
  apply hy
  have hc := heisC_mem (h := h) hω hvw
  have hA := heisA_eq hω hvw hhv
  have hcP : hypProj ω v w (heisC ω h v w) = heisC ω h v w := hypProj_of_mem hω hc
  have hwP := hypProj_w hω hvw
  have e1 : heisG ω h v w x = h x - ω (h x) w • (heisC ω h v w - ω (h v) v • w)
      - ω (h x) (heisC ω h v w) • w := by
    simp only [heisG, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, heisN_apply, hA]
    abel
  rw [e1] at heq'
  rw [map_sub, map_sub, map_smul, map_smul, map_sub, map_smul, hcP, hwP, hypProj_apply (h x)] at heq'
  have key : h x + x = ω (h x) w • h v + (ω (h x) w * ω (h v) v - ω (h x) v) • w := by
    linear_combination (norm := module) heq' - (ω (h x) w) • hA
  rw [key]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end

end CFSG.LeanEval.Ore.PSpGauss
