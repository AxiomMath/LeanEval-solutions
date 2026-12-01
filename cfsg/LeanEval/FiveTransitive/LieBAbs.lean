module

public import LeanEval.FiveTransitive.LieBV
public import LeanEval.FiveTransitive.LieBSL2
public import LeanEval.FiveTransitive.LieBHeisGen
public import LeanEval.FiveTransitive.Lie2AIsoBound

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix CFSG.Applications.LeanEval.FiveTransitive.SL2
open scoped commutatorElement

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

/-- The sign-change isometry `diag(1,-1)` on both `T` and `T'`. -/
@[expose] noncomputable def dT : V2 K W ≃ₗ[K] V2 K W :=
  LinearEquiv.ofLinear
    (LinearMap.prodMap (Matrix.mulVecLin (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) K))
      (LinearMap.prodMap LinearMap.id (Matrix.mulVecLin (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) K))))
    (LinearMap.prodMap (Matrix.mulVecLin (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) K))
      (LinearMap.prodMap LinearMap.id (Matrix.mulVecLin (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) K))))
    (by
      apply LinearMap.ext; intro x
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;>
        · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by
      apply LinearMap.ext; intro x
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;>
        · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])

theorem dT_apply (x : V2 K W) : (dT : V2 K W ≃ₗ[K] V2 K W) x = (![x.1 0, -x.1 1], x.2.1, ![x.2.2 0, -x.2.2 1]) := by
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;>
    · funext i; fin_cases i <;> simp [dT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem dT_mul_self : (dT : V2 K W ≃ₗ[K] V2 K W) * dT = 1 := by
  apply LinearEquiv.ext
  intro x
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext i) <;> (try fin_cases i) <;> simp [dT_apply]

theorem dT_inv : (dT : V2 K W ≃ₗ[K] V2 K W)⁻¹ = dT := by
  rw [inv_eq_iff_mul_eq_one]; exact dT_mul_self

variable (QW : QuadraticForm K W)

theorem Qv_dT (x : V2 K W) : Qv QW (dT x) = Qv QW x := by
  simp [Qv, dT_apply]

/-- `diag(1,-1)` inverts the upper unitriangular `SL₂`-root elements. -/
theorem dT_conj_tU (c : K) :
    (dT : V2 K W ≃ₗ[K] V2 K W) * Lequiv (tU c) 1 * (dT : V2 K W ≃ₗ[K] V2 K W)⁻¹ = Lequiv (tU (-c)) 1 := by
  rw [dT_inv]
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, Lequiv_apply, Lequiv_apply, Lmap_apply, Lmap_apply,
    dT_apply, dT_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext i) <;> (try fin_cases i) <;>
    simp [tU, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem dT_conj_tL (c : K) :
    (dT : V2 K W ≃ₗ[K] V2 K W) * Lequiv (tL c) 1 * (dT : V2 K W ≃ₗ[K] V2 K W)⁻¹ = Lequiv (tL (-c)) 1 := by
  rw [dT_inv]
  apply LinearEquiv.ext
  intro x
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, Lequiv_apply, Lequiv_apply, Lmap_apply, Lmap_apply,
    dT_apply, dT_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (try funext i) <;> (try fin_cases i) <;>
    simp [tL, rmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

section Iso

variable (QW : QuadraticForm K W) (hK : (2 : K) ≠ 0)

/-- The isometry group of `Qv`. -/
@[expose] def isoV2 : Subgroup (V2 K W ≃ₗ[K] V2 K W) where
  carrier := {A | ∀ x, Qv QW (A x) = Qv QW x}
  one_mem' := fun x => rfl
  mul_mem' := fun {A B} hA hB x => by
    show Qv QW (A (B x)) = Qv QW x
    rw [hA, hB]
  inv_mem' := fun {A} hA x => by
    have := hA (A⁻¹ x)
    rw [show A (A⁻¹ x) = x from by simp] at this
    exact this.symm

theorem mem_isoV2 {A : V2 K W ≃ₗ[K] V2 K W} : A ∈ isoV2 QW ↔ ∀ x, Qv QW (A x) = Qv QW x := Iff.rfl

theorem gEquiv_mem_iso (u : Fin 2 → W) (s : K) : gEquiv QW hK u s ∈ isoV2 QW :=
  fun x => Qv_gMap QW hK u s x

theorem Lequiv_mem_iso (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (hℓ : ∀ w, QW (ℓ w) = QW w) : Lequiv γ ℓ ∈ isoV2 QW :=
  fun x => Qv_Lmap QW γ ℓ hℓ x

theorem dT_mem_iso : (dT : V2 K W ≃ₗ[K] V2 K W) ∈ isoV2 QW := fun x => Qv_dT QW x

/-- `-I ∈ SL₂`. -/
@[expose] def negOne : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨-1, by simp [Matrix.det_neg]⟩

theorem uLevi_negOne (u : Fin 2 → W) : uLevi (negOne : Matrix.SpecialLinearGroup (Fin 2) K) 1 u = -u := by
  funext b
  fin_cases b <;> simp [uLevi, negOne, Matrix.one_apply]

theorem gEquiv_zero_mem_omega (v : Fin 2 → W) :
    gEquiv QW hK v 0 ∈ ⁅isoV2 QW, isoV2 QW⁆ := by
  have h0 : Lequiv (negOne : Matrix.SpecialLinearGroup (Fin 2) K) (1 : W ≃ₗ[K] W) ∈ isoV2 QW :=
    Lequiv_mem_iso QW _ _ (fun w => rfl)
  have hg : gEquiv QW hK (-(2 : K)⁻¹ • v) 0 ∈ isoV2 QW := gEquiv_mem_iso QW hK _ _
  have hc := Subgroup.commutator_mem_commutator h0 hg
  have e := Lequiv_conj QW hK negOne (1 : W ≃ₗ[K] W) (fun w => rfl) (-(2 : K)⁻¹ • v) 0
  rw [uLevi_negOne] at e
  rw [commutatorElement_def, e, gEquiv_inv, gEquiv_mul] at hc
  convert hc using 2
  · funext b
    have h2 : (2 : K)⁻¹ + 2⁻¹ = 1 := by field_simp; norm_num
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, neg_smul, neg_neg, two_nsmul, ← add_smul, h2,
      one_smul]
  · simp [kap]

theorem gEquiv_central_mem_omega [Nontrivial W]
    (hnd : ∀ w : W, w ≠ 0 → ∃ w', polar QW w w' ≠ 0) (s : K) :
    gEquiv QW hK 0 s ∈ ⁅isoV2 QW, isoV2 QW⁆ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨w', hw'⟩ := hnd w hw
  set b := polar QW w w' with hb
  have hcomm := gEquiv_comm QW hK ![0, w] ![s • b⁻¹ • w', 0] 0 0
  have hk : kap QW ![0, w] ![s • b⁻¹ • w', 0] = s := by
    simp [kap, QuadraticMap.polar_smul_right, ← hb, mul_comm s]
    field_simp
  rw [hk] at hcomm
  have ha := gEquiv_zero_mem_omega QW hK ![0, w]
  have hb' := gEquiv_zero_mem_omega QW hK ![s • b⁻¹ • w', 0]
  rw [← hcomm]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb') (Subgroup.inv_mem _ ha))
    (Subgroup.inv_mem _ hb')

theorem Eg_le_omega [Nontrivial W] (hnd : ∀ w : W, w ≠ 0 → ∃ w', polar QW w w' ≠ 0) :
    Eg QW hK ≤ ⁅isoV2 QW, isoV2 QW⁆ := by
  rintro _ ⟨u, s, rfl⟩
  have h1 := gEquiv_zero_mem_omega QW hK u
  have h2 := gEquiv_central_mem_omega QW hK hnd s
  have := Subgroup.mul_mem _ h1 h2
  rwa [gEquiv_mul, add_zero, zero_add, kap_zero_right, mul_zero, add_zero] at this

end Iso

section Levi

open scoped commutatorElement

variable (QW : QuadraticForm K W) (hK : (2 : K) ≠ 0)

/-- Data of the extra Levi-type isometries of `W` (rank-one `SL₂`'s) used to make `E/Z` irreducible. -/
structure LeviData (QW : QuadraticForm K W) (m : ℕ) where
  ψ : Fin m → (Matrix.SpecialLinearGroup (Fin 2) K →* (W ≃ₗ[K] W))
  ψ_iso : ∀ j γ w, QW (ψ j γ w) = QW w
  d : Fin m → (W ≃ₗ[K] W)
  d_iso : ∀ j w, QW (d j w) = QW w
  d_conjU : ∀ j c, d j * ψ j (tU c) * (d j)⁻¹ = ψ j (tU (-c))
  d_conjL : ∀ j c, d j * ψ j (tL c) * (d j)⁻¹ = ψ j (tL (-c))
  irr : ∀ S : Submodule K W, (∀ j γ, ∀ w ∈ S, ψ j γ w ∈ S) → S = ⊥ ∨ S = ⊤

variable {QW} {m : ℕ} (LD : LeviData QW m)

/-- `γ ↦ Lequiv γ 1`. -/
@[expose] noncomputable def phiT : Matrix.SpecialLinearGroup (Fin 2) K →* (V2 K W ≃ₗ[K] V2 K W) where
  toFun γ := Lequiv γ 1
  map_one' := Lequiv_one
  map_mul' a b := by rw [Lequiv_mul, mul_one]

/-- `γ ↦ Lequiv 1 (ψ_j γ)`. -/
@[expose] noncomputable def liftψ (j : Fin m) :
    Matrix.SpecialLinearGroup (Fin 2) K →* (V2 K W ≃ₗ[K] V2 K W) where
  toFun γ := Lequiv 1 (LD.ψ j γ)
  map_one' := by simp [Lequiv_one]
  map_mul' a b := by rw [Lequiv_mul, mul_one, map_mul]

/-- The group `K_g` generated by `E`, `φ_T(SL₂)` and the `ψ_j(SL₂)`. -/
@[expose] noncomputable def Kgrp : Subgroup (V2 K W ≃ₗ[K] V2 K W) :=
  Subgroup.closure ((Eg QW hK : Set (V2 K W ≃ₗ[K] V2 K W)) ∪ (Set.range (phiT (K := K) (W := W))) ∪
    ⋃ j, Set.range (liftψ LD j))

theorem Eg_le_Kgrp : Eg QW hK ≤ Kgrp hK LD := fun x hx =>
  Subgroup.subset_closure (Or.inl (Or.inl hx))

theorem phiT_mem_Kgrp (γ : Matrix.SpecialLinearGroup (Fin 2) K) : phiT γ ∈ Kgrp hK LD :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨γ, rfl⟩))

theorem liftψ_mem_Kgrp (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    liftψ LD j γ ∈ Kgrp hK LD :=
  Subgroup.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨γ, rfl⟩⟩))

theorem phiT_mem_iso (γ : Matrix.SpecialLinearGroup (Fin 2) K) : phiT γ ∈ isoV2 QW :=
  Lequiv_mem_iso QW γ 1 (fun w => rfl)

theorem liftψ_mem_iso (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) : liftψ LD j γ ∈ isoV2 QW :=
  Lequiv_mem_iso QW 1 (LD.ψ j γ) (LD.ψ_iso j γ)

theorem Lequiv_one_inv (ℓ : W ≃ₗ[K] W) :
    (Lequiv (1 : Matrix.SpecialLinearGroup (Fin 2) K) ℓ)⁻¹ = Lequiv 1 ℓ⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, Lequiv_mul, mul_one, mul_inv_cancel, Lequiv_one]

include hK in
theorem phiT_le_omega (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    phiT γ ∈ ⁅isoV2 QW, isoV2 QW⁆ :=
  SL2.image_le_commutator hK phiT (isoV2 QW) dT (dT_mem_iso QW) (phiT_mem_iso (QW := QW))
    (fun c => dT_conj_tU c) (fun c => dT_conj_tL c) γ

include hK in
theorem liftψ_le_omega (j : Fin m) (γ : Matrix.SpecialLinearGroup (Fin 2) K) :
    liftψ LD j γ ∈ ⁅isoV2 QW, isoV2 QW⁆ := by
  refine SL2.image_le_commutator hK (liftψ LD j) (isoV2 QW) (Lequiv 1 (LD.d j))
    (Lequiv_mem_iso QW 1 _ (LD.d_iso j)) (liftψ_mem_iso LD j) ?_ ?_ γ
  · intro c
    show Lequiv 1 (LD.d j) * Lequiv 1 (LD.ψ j (tU c)) * (Lequiv 1 (LD.d j))⁻¹ = Lequiv 1 (LD.ψ j (tU (-c)))
    rw [Lequiv_one_inv, Lequiv_mul, Lequiv_mul, mul_one, mul_one, LD.d_conjU]
  · intro c
    show Lequiv 1 (LD.d j) * Lequiv 1 (LD.ψ j (tL c)) * (Lequiv 1 (LD.d j))⁻¹ = Lequiv 1 (LD.ψ j (tL (-c)))
    rw [Lequiv_one_inv, Lequiv_mul, Lequiv_mul, mul_one, mul_one, LD.d_conjL]

theorem Kgrp_le_omega [Nontrivial W] (hnd : ∀ w : W, w ≠ 0 → ∃ w', polar QW w w' ≠ 0) :
    Kgrp hK LD ≤ ⁅isoV2 QW, isoV2 QW⁆ := by
  rw [Kgrp, Subgroup.closure_le]
  rintro _ ((h | ⟨γ, rfl⟩) | h)
  · exact Eg_le_omega QW hK hnd h
  · exact phiT_le_omega hK γ
  · obtain ⟨j, γ, rfl⟩ := Set.mem_iUnion.mp h
    exact liftψ_le_omega hK LD j γ

end Levi

section Norm

open scoped commutatorElement

variable (QW : QuadraticForm K W) (hK : (2 : K) ≠ 0) {m : ℕ} (LD : LeviData QW m)

theorem uLevi_zero (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W) :
    uLevi γ ℓ (0 : Fin 2 → W) = 0 := by
  funext b; simp [uLevi]

/-- Elements normalising both `E` and `Z` (and their inverses do). -/
@[expose] def NormGood : Subgroup (V2 K W ≃ₗ[K] V2 K W) where
  carrier := {k | (∀ x ∈ Eg QW hK, k * x * k⁻¹ ∈ Eg QW hK) ∧ (∀ x ∈ Eg QW hK, k⁻¹ * x * k ∈ Eg QW hK) ∧
    (∀ x ∈ Zg QW hK, k * x * k⁻¹ ∈ Zg QW hK) ∧ (∀ x ∈ Zg QW hK, k⁻¹ * x * k ∈ Zg QW hK)}
  one_mem' := ⟨by simp, by simp, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have := ha1 _ (hb1 x hx); simpa [mul_assoc] using this
    · have := hb2 _ (ha2 x hx); simpa [mul_assoc] using this
    · have := ha3 _ (hb3 x hx); simpa [mul_assoc] using this
    · have := hb4 _ (ha4 x hx); simpa [mul_assoc] using this
  inv_mem' := by
    rintro a ⟨ha1, ha2, ha3, ha4⟩
    exact ⟨fun x hx => by simpa using ha2 x hx, fun x hx => by simpa using ha1 x hx,
      fun x hx => by simpa using ha4 x hx, fun x hx => by simpa using ha3 x hx⟩

theorem Eg_mem_NormGood {k : V2 K W ≃ₗ[K] V2 K W} (hk : k ∈ Eg QW hK) : k ∈ NormGood QW hK := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hk hx) (Subgroup.inv_mem _ hk)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hk) hx) hk
  · rw [Eg_comm_Zg QW hK hk hx]; exact hx
  · have := Eg_comm_Zg QW hK (Subgroup.inv_mem _ hk) hx
    rw [inv_inv] at this
    rw [this]; exact hx

theorem Lequiv_mem_NormGood (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W)
    (hℓ : ∀ w, QW (ℓ w) = QW w) : Lequiv γ ℓ ∈ NormGood QW hK := by
  have key : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) K) (ℓ : W ≃ₗ[K] W), (∀ w, QW (ℓ w) = QW w) →
      (∀ x ∈ Eg QW hK, Lequiv γ ℓ * x * (Lequiv γ ℓ)⁻¹ ∈ Eg QW hK) ∧
      (∀ x ∈ Zg QW hK, Lequiv γ ℓ * x * (Lequiv γ ℓ)⁻¹ ∈ Zg QW hK) := by
    intro γ ℓ hℓ
    constructor
    · rintro _ ⟨u, s, rfl⟩
      rw [Lequiv_conj QW hK γ ℓ hℓ]
      exact ⟨_, _, rfl⟩
    · rintro _ ⟨s, rfl⟩
      rw [Lequiv_conj QW hK γ ℓ hℓ, uLevi_zero]
      exact ⟨_, rfl⟩
  have hinv : (Lequiv γ ℓ)⁻¹ = Lequiv γ⁻¹ ℓ⁻¹ := by
    rw [inv_eq_iff_mul_eq_one, Lequiv_mul, mul_inv_cancel, mul_inv_cancel, Lequiv_one]
  have hℓ' : ∀ w, QW (ℓ⁻¹ w) = QW w := fun w => by
    have := hℓ (ℓ⁻¹ w)
    rw [show ℓ (ℓ⁻¹ w) = w from by simp] at this
    exact this.symm
  have hinv2 : (Lequiv γ⁻¹ ℓ⁻¹)⁻¹ = Lequiv γ ℓ := by rw [← hinv, inv_inv]
  obtain ⟨a1, a2⟩ := key γ ℓ hℓ
  obtain ⟨b1, b2⟩ := key γ⁻¹ ℓ⁻¹ hℓ'
  refine ⟨a1, fun x hx => ?_, a2, fun x hx => ?_⟩
  · rw [hinv]; have := b1 x hx; rwa [hinv2] at this
  · rw [hinv]; have := b2 x hx; rwa [hinv2] at this

theorem Kgrp_le_NormGood : Kgrp hK LD ≤ NormGood QW hK := by
  rw [Kgrp, Subgroup.closure_le]
  rintro _ ((h | ⟨γ, rfl⟩) | h)
  · exact Eg_mem_NormGood QW hK h
  · exact Lequiv_mem_NormGood QW hK γ 1 (fun w => rfl)
  · obtain ⟨j, γ, rfl⟩ := Set.mem_iUnion.mp h
    exact Lequiv_mem_NormGood QW hK 1 (LD.ψ j γ) (LD.ψ_iso j γ)

end Norm

end BV


end CFSG.Applications.LeanEval.FiveTransitive
