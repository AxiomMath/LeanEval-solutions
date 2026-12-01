module

public import LeanEval.FiveTransitive.LieCGeoTv

public section

/-!
# Irreducibility of `E/Z` under `P₁` (`hirr'`)
-/

namespace CFSG.Applications.LeanEval.FiveTransitive.SpGeo

open Matrix MulAction CFSG.Open CFSG.Applications.LeanEval.FiveTransitive.SpClass

set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] (k : ℕ)

/-- Underlying matrix of an element of `P₁`. -/
@[expose] def gm (a : ↥(P1g k K)) : Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K :=
  ((a.1 : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K).val

theorem gm_mul (a b : ↥(P1g k K)) : gm k (a * b) = gm k a * gm k b := rfl

theorem gm_mul_inv (a : ↥(P1g k K)) : gm k a * gm k a⁻¹ = 1 := by
  rw [← gm_mul, mul_inv_cancel]; rfl

theorem gm_mem_E' (a : ↥(P1g k K)) :
    a ∈ E' k K ↔ ∃ u c, IsW k u ∧ gm k a = tauMat k u c := Iff.rfl

theorem gm_mem_Z' (a : ↥(P1g k K)) :
    a ∈ Z' k K ↔ ∃ c, gm k a = tauMat k 0 c := Iff.rfl

theorem gm_isometry (a : ↥(P1g k K)) (x y : Fin (k + 1) ⊕ Fin (k + 1) → K) :
    B (gm k a *ᵥ x) (gm k a *ᵥ y) = B x y := by
  have : ((a.1 : StatedSp (k + 1) K) : GL (Fin (k + 1) ⊕ Fin (k + 1)) K) ∈ isoSp (k + 1) K := by
    rw [← statedSp_eq]; exact a.1.2
  exact this x y

theorem gm_e0 (a : ↥(P1g k K)) : gm k a *ᵥ e0 k K = e0 k K := a.2

theorem IsW.smul' {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (c : K) : IsW k (c • u) := by
  simp [IsW, hu.1, hu.2]

theorem conj_tauMat (P : Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) K)
    (hP : ∀ x y, B (P *ᵥ x) (P *ᵥ y) = B x y) (he : P *ᵥ e0 k K = e0 k K)
    (u : Fin (k + 1) ⊕ Fin (k + 1) → K) (c : K) :
    P * tauMat k u c = tauMat k (P *ᵥ u) c * P := by
  apply matrix_ext_mulVec; intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, tauMat_mulVec, tauMat_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, he]
  have h1 : B (P *ᵥ x) (e0 k K) = B x (e0 k K) := by
    conv_lhs => rw [← he]
    exact hP _ _
  rw [h1, hP x u]

theorem B_e0_W (w : Fin (k + 1) ⊕ Fin (k + 1) → K) (hw : IsW k w) : B (e0 k K) w = 0 := by
  rw [B_e0_left, hw.2]

/-- Commutator step. -/
theorem comm_step (A : Subgroup ↥(P1g k K)) (hA : A.Normal) {u : Fin (k + 1) ⊕ Fin (k + 1) → K}
    (hu : IsW k u) {c : K} {g : ↥(P1g k K)} (hg : g ∈ A) (hgm : gm k g = tauMat k u c)
    {w : Fin (k + 1) ⊕ Fin (k + 1) → K} (hw : IsW k w) (a : K) :
    ∃ c', ∃ h ∈ A, gm k h = tauMat k ((a * B u w) • w) c' := by
  set T : ↥(P1g k K) := ⟨tvLift k w a, tvLift_mem_P1g k hw a⟩ with hT
  have hTm : gm k T = tvLMat k w a := rfl
  have hTv : ∀ x, gm k T *ᵥ x = x + (a * B x w) • w := fun x => tvLift_mulVec k w x a
  have hc := conj_tauMat k (gm k T) (gm_isometry k T) (gm_e0 k T) u c
  rw [← hgm] at hc
  have hmem : T * g * T⁻¹ * g⁻¹ ∈ A := A.mul_mem (hA.conj_mem g hg T) (A.inv_mem hg)
  refine ⟨-B u ((a * B u w) • w), T * g * T⁻¹ * g⁻¹, hmem, ?_⟩
  have hδ : IsW k ((a * B u w) • w) := hw.smul' k _
  have hTu : gm k T *ᵥ u = (a * B u w) • w + u := by rw [hTv]; exact add_comm _ _
  rw [hTu] at hc
  have hτ : tauMat k ((a * B u w) • w + u) c =
      tauMat k ((a * B u w) • w) (-B u ((a * B u w) • w)) * tauMat k u c := by
    rw [tauMat_mul k hδ hu]; congr 1; ring
  have h1 : gm k (T * g * T⁻¹) = tauMat k ((a * B u w) • w + u) c := by
    rw [gm_mul, gm_mul, hc, Matrix.mul_assoc, gm_mul_inv, Matrix.mul_one]
  rw [gm_mul, h1, hτ, Matrix.mul_assoc, ← hgm, gm_mul_inv, Matrix.mul_one]

/-- A nonzero `u ∈ W` pairs nontrivially with some `w ∈ W`. -/
theorem exists_pair {u : Fin (k + 1) ⊕ Fin (k + 1) → K} (hu : IsW k u) (hne : u ≠ 0) :
    ∃ w, IsW k w ∧ B u w ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; exact hne (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  rcases j with i | i
  · have hi : i ≠ 0 := by rintro rfl; exact hj hu.1
    refine ⟨Pi.single (Sum.inr i) 1, ⟨?_, ?_⟩, ?_⟩
    · simp
    · simp [Pi.single_apply, hi.symm]
    · rw [B_eq]; simpa [Pi.single_apply] using hj
  · have hi : i ≠ 0 := by rintro rfl; exact hj hu.2
    refine ⟨Pi.single (Sum.inl i) 1, ⟨?_, ?_⟩, ?_⟩
    · simp [Pi.single_apply, hi.symm]
    · simp
    · rw [B_eq]; simpa [Pi.single_apply] using hj

theorem hirr'' [Finite K] (h2 : (2 : K) ≠ 0) (hk : 1 ≤ k) :
    ∀ A : Subgroup ↥(P1g k K), Z' k K ≤ A → A ≤ E' k K → A.Normal → A = Z' k K ∨ A = E' k K := by
  intro A hZA hAE hA
  by_cases hAZ : A ≤ Z' k K
  · exact Or.inl (le_antisymm hAZ hZA)
  right
  apply le_antisymm hAE
  -- the set of `w` with a lift in `A`
  let P : (Fin (k + 1) ⊕ Fin (k + 1) → K) → Prop := fun w =>
    IsW k w ∧ ∃ c, ∃ g ∈ A, gm k g = tauMat k w c
  have Padd : ∀ w w', P w → P w' → P (w + w') := by
    rintro w w' ⟨hw, c, g, hg, hgm⟩ ⟨hw', c', g', hg', hgm'⟩
    exact ⟨hw.add k hw', c + c' + B w' w, g * g', A.mul_mem hg hg', by
      rw [gm_mul, hgm, hgm', tauMat_mul k hw hw']⟩
  have Pstep : ∀ u, P u → ∀ w, IsW k w → ∀ a : K, P ((a * B u w) • w) := by
    rintro u ⟨hu, c, g, hg, hgm⟩ w hw a
    obtain ⟨c', h, hh, hhm⟩ := comm_step k A hA hu hg hgm hw a
    exact ⟨hw.smul' k _, c', h, hh, hhm⟩
  obtain ⟨a0, ha0, ha0Z⟩ := Set.not_subset.1 hAZ
  obtain ⟨u, c, hu, hu_m⟩ := (gm_mem_E' k a0).1 (hAE ha0)
  have hune : u ≠ 0 := by
    rintro rfl
    exact ha0Z ((gm_mem_Z' k a0).2 ⟨c, hu_m⟩)
  have Pu : P u := ⟨hu, c, a0, ha0, hu_m⟩
  obtain ⟨w0, hw0, hB0⟩ := exists_pair k hu hune
  have Pnz : ∀ w, IsW k w → B u w ≠ 0 → P w := by
    intro w hw hB
    have := Pstep u Pu w hw (B u w)⁻¹
    rwa [inv_mul_cancel₀ hB, one_smul] at this
  have Pall : ∀ w, IsW k w → P w := by
    intro w hw
    by_cases hB : B u w = 0
    · have h1 : P (w + w0) := Pnz _ (hw.add k hw0) (by rw [B_add_right, hB, zero_add]; exact hB0)
      have h2 : P ((-1 : K) • w0) := by
        have := Pstep u Pu w0 hw0 (-(B u w0)⁻¹)
        rwa [neg_mul, inv_mul_cancel₀ hB0] at this
      have := Padd _ _ h1 h2
      simpa using this
    · exact Pnz w hw hB
  intro e he
  obtain ⟨w, c, hw, hem⟩ := (gm_mem_E' k e).1 he
  obtain ⟨-, c', g, hg, hgm⟩ := Pall w hw
  have hgE : g ∈ E' k K := hAE hg
  obtain ⟨u2, c2, hu2, hm2⟩ := (gm_mem_E' k (g⁻¹ * e)).1 ((E' k K).mul_mem ((E' k K).inv_mem hgE) he)
  have hprod : gm k e = gm k g * gm k (g⁻¹ * e) := by
    rw [← gm_mul, mul_inv_cancel_left]
  rw [hem, hgm, hm2, tauMat_mul k hw hu2] at hprod
  have := (tauMat_injective k hw (hw.add k hu2) hprod).1
  have hu20 : u2 = 0 := by
    have : w + u2 = w + 0 := by rw [add_zero]; exact this.symm
    exact add_left_cancel this
  have hz : g⁻¹ * e ∈ Z' k K := (gm_mem_Z' k _).2 ⟨c2, by rw [hm2, hu20]⟩
  have : g * (g⁻¹ * e) ∈ A := A.mul_mem hg (hZA hz)
  simpa using this

end CFSG.Applications.LeanEval.FiveTransitive.SpGeo
