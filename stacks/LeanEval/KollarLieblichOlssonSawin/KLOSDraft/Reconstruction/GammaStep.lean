module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.GammaProd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearCompat

set_option maxSynthPendingDepth 3

/-!
# `σ_m = σ_1` and the compatible scalings (KLOS 4.2.6, N4.2.6b)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Function

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y]

section ProdL

variable (κ : Type u) [Field κ] [Algebra κ X.functionField] {D : Div X}

/-- The product of `m` sections of `L(D)`, as a section of `L(mD)`. -/
def prodL {m : ℕ} (v : Fin m → L κ ((1 : ℕ) • D)) : L κ (m • D) :=
  ⟨∏ i, (v i : X.functionField), prod_mem_L' κ _ fun i => (v i).2⟩

theorem coe_prodL {m : ℕ} (v : Fin m → L κ ((1 : ℕ) • D)) :
    (prodL κ v : X.functionField) = ∏ i, (v i : X.functionField) := rfl

theorem coe_prodL_update {m : ℕ} (v : Fin m → L κ ((1 : ℕ) • D)) (i : Fin m)
    (x : L κ ((1 : ℕ) • D)) : (prodL κ (update v i x) : X.functionField) =
      (x : X.functionField) * ∏ k ∈ Finset.univ.erase i, (v k : X.functionField) := by
  classical
  rw [coe_prodL, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]

theorem prodL_update_add {m : ℕ} (v : Fin m → L κ ((1 : ℕ) • D)) (i : Fin m) (x y : L κ ((1 : ℕ) • D)) :
    prodL κ (update v i (x + y)) = prodL κ (update v i x) + prodL κ (update v i y) := by
  classical
  apply Subtype.ext
  simp only [Submodule.coe_add, coe_prodL_update, add_mul]

theorem prodL_update_smul {m : ℕ} (v : Fin m → L κ ((1 : ℕ) • D)) (i : Fin m) (a : κ)
    (x : L κ ((1 : ℕ) • D)) :
    prodL κ (update v i (a • x)) = a • prodL κ (update v i x) := by
  classical
  apply Subtype.ext
  simp only [Submodule.coe_smul, coe_prodL_update, smul_mul_assoc]

theorem prodL_update_ne_zero {m : ℕ} (v : Fin m → L κ ((1 : ℕ) • D)) (hv : ∀ i, v i ≠ 0)
    (i : Fin m) (x : L κ ((1 : ℕ) • D)) (hx : x ≠ 0) : prodL κ (update v i x) ≠ 0 := by
  classical
  intro h
  have := congrArg Subtype.val h
  simp only [coe_prodL, ZeroMemClass.coe_zero] at this
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 this
  by_cases hki : k = i
  · subst hki; rw [update_self] at hk; exact hx (Subtype.ext hk)
  · rw [update_of_ne hki] at hk; exact hv k (Subtype.ext hk)

end ProdL

section Step

variable [IsNormal X] [IsNormal Y] (κX κY : Type u) [Field κX] [CharZero κX]
  [Algebra κX X.functionField] [Field κY] [CharZero κY] [Algebra κY Y.functionField]
  (hκX : IsConstantField X κX) (hκY : IsConstantField Y κY)
  {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) {D : Div X}

/-- KLOS 4.2.6 and N4.2.6b: `σ_m = σ_1`, and `ψ_m (v₁⋯v_m) = c • ψ_1 v₁ ⋯ ψ_1 v_m` for a constant
`c` and all tuples. -/
theorem sigma_eq_and_scaling [FiniteDimensional κX (L κX ((1 : ℕ) • D))]
    (h2 : 2 ≤ Module.finrank κX (L κX ((1 : ℕ) • D))) {m : ℕ} (hm : 1 ≤ m)
    {σ1 σm : κX ≃+* κY}
    {ψ1 : L κX ((1 : ℕ) • D) →ₛₗ[(σ1 : κX →+* κY)] L κY ((1 : ℕ) • D.map Φ)}
    (hψ1 : Injective ψ1)
    {ψm : L κX (m • D) →ₛₗ[(σm : κX →+* κY)] L κY (m • D.map Φ)} (hψm : Injective ψm)
    (W1 : Set (Submodule κX (L κX ((1 : ℕ) • D)))) (Wm : Set (Submodule κX (L κX (m • D))))
    (hs1 : ∀ (f : L κX ((1 : ℕ) • D)) (hf : f ≠ 0) (hψ : ψ1 f ≠ 0), (∃ l ∈ W1, f ∈ l) →
      projMap κX κY hκX hκY hΦ ((1 : ℕ) • D) (Projectivization.mk κX f hf) =
        Projectivization.mk κY (ψ1 f) hψ)
    (hsm : ∀ (f : L κX (m • D)) (hf : f ≠ 0) (hψ : ψm f ≠ 0), (∃ l ∈ Wm, f ∈ l) →
      projMap κX κY hκX hκY hΦ (m • D) (Projectivization.mk κX f hf) =
        Projectivization.mk κY (ψm f) hψ)
    (hpack : ∃ V : Set (Fin m → L κX ((1 : ℕ) • D)), IsZariskiOpen (k := κX) V ∧ V.Nonempty ∧
      ∀ v ∈ V, (∀ i, InSweep κX W1 (v i)) ∧ InSweep κX Wm (prodL κX v)) :
    (∀ a, σm a = σ1 a) ∧ ∃ c : κY, c ≠ 0 ∧ ∀ v : Fin m → L κX ((1 : ℕ) • D),
      ((ψm (prodL κX v) : L κY (m • D.map Φ)) : Y.functionField) =
        c • ∏ i, ((ψ1 (v i) : L κY ((1 : ℕ) • D.map Φ)) : Y.functionField) := by
  classical
  obtain ⟨V, hVo, ⟨v0, hv0⟩, hV⟩ := hpack
  have hprop : ∀ v ∈ V, ∃ c : κY, ((ψm (prodL κX v) : L κY (m • D.map Φ)) : Y.functionField) =
      c • ∏ i, ((ψ1 (v i) : L κY ((1 : ℕ) • D.map Φ)) : Y.functionField) := fun v hv =>
    psi_prod_proportional κX κY hκX hκY hΦ hψ1 hψm W1 Wm hs1 hsm v
      (fun i => ⟨((hV v hv).1 i).1, ((hV v hv).1 i).2⟩) (hV v hv).2.2
  have hσ : ∀ a, σm a = σ1 a := by
    have hne0 : ∀ i, v0 i ≠ 0 := fun i => ((hV v0 hv0).1 i).1
    have hm0 : 0 < m := hm
    let i0 : Fin m := ⟨0, hm0⟩
    have hψ1ne : ∀ x : L κX ((1 : ℕ) • D), x ≠ 0 →
        ((ψ1 x : L κY ((1 : ℕ) • D.map Φ)) : Y.functionField) ≠ 0 := fun x hx h =>
      hx (hψ1 ((Subtype.ext h).trans (map_zero ψ1).symm))
    let e' : Y.functionField := ∏ k ∈ Finset.univ.erase i0,
      ((ψ1 (v0 k) : L κY ((1 : ℕ) • D.map Φ)) : Y.functionField)
    have he' : e' ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hψ1ne _ (hne0 k)
    have hB : ∀ s : L κX ((1 : ℕ) • D), ∏ k, ((ψ1 (update v0 i0 s k) :
        L κY ((1 : ℕ) • D.map Φ)) : Y.functionField) =
        ((ψ1 s : L κY ((1 : ℕ) • D.map Φ)) : Y.functionField) * e' := by
      intro s
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), update_self]
      congr 1
      exact Finset.prod_congr rfl fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]
    refine sigma_eq_of_proportional (N := L κX ((1 : ℕ) • D)) (M := Y.functionField) σm σ1
      (fun s => ((ψm (prodL κX (update v0 i0 s)) : L κY (m • D.map Φ)) : Y.functionField))
      (fun s => ∏ k, ((ψ1 (update v0 i0 s k) : L κY ((1 : ℕ) • D.map Φ)) : Y.functionField))
      ?_ ?_ ?_ ?_ ?_ ?_ (U := {s | update v0 i0 s ∈ V}) ?_ (u0 := v0 i0)
      (by simpa using hv0) (hne0 i0) h2 (fun s hs => hprop _ hs)
    · intro x y
      simp only [prodL_update_add, map_add, Submodule.coe_add]
    · intro a x
      simp only [prodL_update_smul, map_smulₛₗ, Submodule.coe_smul]
      rfl
    · intro x y
      simp only [hB, map_add, Submodule.coe_add, add_mul]
    · intro a x
      simp only [hB, map_smulₛₗ, Submodule.coe_smul, smul_mul_assoc]
      rfl
    · intro x hx h
      have h1 := prodL_update_ne_zero κX v0 hne0 i0 x hx
      exact h1 (hψm ((Subtype.ext h).trans (map_zero ψm).symm))
    · intro x y hxy
      have := hxy
      simp only [hB] at this
      exact hψ1 (Subtype.ext (mul_right_cancel₀ he' this))
    · intro a b t0 h
      have key : ∀ t : κX, update v0 i0 (a + t • b) = update v0 i0 a + t • (Pi.single i0 b : Fin m → L κX ((1 : ℕ) • D)) := by
        intro t
        funext k
        by_cases hk : k = i0
        · subst hk; simp
        · simp [update_of_ne hk, Pi.single_eq_of_ne hk]
      have := hVo.lineGen (update v0 i0 a) (Pi.single i0 b : Fin m → L κX ((1 : ℕ) • D)) t0 (by rw [← key]; exact h)
      refine this.subset fun t ht => ?_
      simp only [Set.mem_setOf_eq] at ht ⊢
      rwa [← key]
  refine ⟨hσ, ?_⟩
  obtain rfl : σm = σ1 := RingEquiv.ext hσ
  exact ring_compat σm m (L κX ((1 : ℕ) • D)) (L κX (m • D)) (L κY ((1 : ℕ) • D.map Φ))
    (L κY (m • D.map Φ)) (fun v => prod_mem_L' κX _ fun i => (v i).2)
    (fun w => prod_mem_L' κY _ fun i => (w i).2) ψ1 ψm hψ1 hψm
    (hVo.isZariskiDense ⟨v0, hv0⟩) (fun v hv _ => hprop v hv)

end Step

end KLOS

end
