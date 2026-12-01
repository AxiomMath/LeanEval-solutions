module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.GammaLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.Variant

set_option maxSynthPendingDepth 3

/-!
# The bijections `Φ_m` and the semilinear maps `ψ_m` (KLOS 3.3.14)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y]

theorem divisorOf_mul {f g : X.functionField} (hf : f ≠ 0) (hg : g ≠ 0) :
    divisorOf (f * g) = divisorOf f + divisorOf g := by
  funext y
  exact Scheme.ord_mul hf hg

theorem divisorOf_prod {ι : Type*} (s : Finset ι) (f : ι → X.functionField) (hf : ∀ i ∈ s, f i ≠ 0) :
    divisorOf (∏ i ∈ s, f i) = ∑ i ∈ s, divisorOf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext y
    simpa [divisorOf] using ord_one y.1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      divisorOf_mul (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem Div.map_sum (Φ : X ≃ₜ Y) {ι : Type*} (s : Finset ι) (D : ι → Div X) :
    (∑ i ∈ s, D i).map Φ = ∑ i ∈ s, (D i).map Φ := by
  funext y
  simp [Div.map, Finset.sum_apply]

theorem mem_sweep_iff {κ : Type*} [Field κ] {V : Type*} [AddCommGroup V] [Module κ V]
    (W : Set (Submodule κ V)) (v : V) (hv : v ≠ 0) :
    Projectivization.mk κ v hv ∈ sweep W ↔ ∃ l ∈ W, v ∈ l := by
  simp only [sweep, Set.mem_setOf_eq, Projectivization.submodule_mk,
    Submodule.span_singleton_le_iff_mem]

section Psi

variable [IsNormal X] [IsNormal Y] (κX κY : Type u) [Field κX] [CharZero κX]
  [Algebra κX X.functionField] [Field κY] [CharZero κY] [Algebra κY Y.functionField]
  (hκX : IsConstantField X κX) (hκY : IsConstantField Y κY)

/-- KLOS 3.3.14: the variant fundamental theorem applied to `Φ_m`. -/
theorem exists_psi (hX : GoodVariety X κX) (hY : GoodVariety Y κY)
    {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) {D : Div X} (hD : IsBasisAmple X D)
    (WX : (m : ℕ) → Set (Submodule κX (L κX (m • D)))) (hWX : Package κX D WX)
    (WY : (m : ℕ) → Set (Submodule κY (L κY (m • D.map Φ)))) (hWY : Package κY (D.map Φ) WY)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ (σ : κX ≃+* κY) (ψ : L κX (m • D) →ₛₗ[(σ : κX →+* κY)] L κY (m • D.map Φ)),
      Function.Bijective ψ ∧ ∀ (f : L κX (m • D)) (hf : f ≠ 0),
        (∃ l ∈ WX m, f ∈ l) →
        ∀ hψ : ψ f ≠ 0, projMap κX κY hκX hκY hΦ (m • D) (Projectivization.mk κX f hf) =
          Projectivization.mk κY (ψ f) hψ := by
  obtain ⟨K, _, _, fX, hfX⟩ := hX.projective
  obtain ⟨K', _, _, fY, hfY⟩ := hY.projective
  haveI : FiniteDimensional κX (L κX (m • D)) :=
    finiteDimensional_L hX.normal fX hfX κX hκX (hD.smul hm)
  haveI : FiniteDimensional κY (L κY (m • D.map Φ)) :=
    finiteDimensional_L hY.normal fY hfY κY hκY (isAmpleDiv_map hΦ (hD.smul hm))
  obtain ⟨hl1, hl2, hl3⟩ := hWX.lines m hm
  obtain ⟨hl1', hl2', hl3'⟩ := hWY.lines m hm
  obtain ⟨-, -, σ, ψ, hψ, h⟩ := variant_ftpg (hWX.rank m hm) (hWY.rank m hm)
    (projMap κX κY hκX hκY hΦ (m • D)) (WX m) (fun l hl => (hl1 l hl).1) hl2 hl3
    (fun l hl => projMap_image_definable κX κY hκX hκY hΦ (hD.smul hm) l (hl1 l hl).2)
    (WY m) (fun l hl => (hl1' l hl).1) hl2' hl3'
    (fun l hl => projMap_symm_image_definable κX κY hκX hκY hΦ (hD.smul hm) l (hl1' l hl).2)
  refine ⟨σ, ψ, hψ, fun f hf hs hψf => ?_⟩
  exact h f hf hψf ((mem_sweep_iff _ f hf).2 hs)

end Psi

end KLOS

end
