module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.GammaMul

set_option maxSynthPendingDepth 3

/-!
# From the bijections `Φ_m` to a semilinear graded isomorphism of section rings
(KLOS 3.3.14, 4.2.6, N4.2.6b, N4.2.7 algebra)

Given the packages on both sides, `Φ_m = projMap` satisfies the hypotheses of the variant
fundamental theorem `KLOS.variant_ftpg` (3.3.14), giving field isomorphisms `σ_m` and
`σ_m`-semilinear bijections `γ_m` with `Φ_m = ℙ(γ_m)` on the sweep of `W m`. Sums of general
divisors (package (b)) give `σ_m = σ_1` (4.2.6) and, after rescaling, `γ_m(v₁⋯v_m) = γ_1(v₁)⋯γ_1(v_m)`
(N4.2.6b); as the section ring is generated in degree one, the `γ_m` form a multiplicative family.
(`γ 0` is `σ` on constants.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y]

theorem exists_gamma (κX κY : Type u) [Field κX] [CharZero κX] [Algebra κX X.functionField]
    [Field κY] [CharZero κY] [Algebra κY Y.functionField]
    (hX : GoodVariety X κX) (hY : GoodVariety Y κY)
    {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) {D : Div X} (hD : IsBasisAmple X D)
    (WX : (m : ℕ) → Set (Submodule κX (L κX (m • D)))) (hWX : Package κX D WX)
    (WY : (m : ℕ) → Set (Submodule κY (L κY (m • D.map Φ)))) (hWY : Package κY (D.map Φ) WY)
    (hgen : GeneratedInDegreeOne κX D) :
    ∃ (σ : κX ≃+* κY) (γ : ∀ m : ℕ, L κX (m • D) →ₛₗ[(σ : κX →+* κY)] L κY (m • D.map Φ)),
      (∀ m, Function.Bijective (γ m)) ∧
      (∀ m n (f : L κX (m • D)) (g : L κX (n • D))
        (h : (f : X.functionField) * (g : X.functionField) ∈ L κX ((m + n) • D)),
        ((γ (m + n) ⟨_, h⟩ : L κY _) : Y.functionField) =
          (γ m f : Y.functionField) * (γ n g : Y.functionField)) ∧
      (∀ m, 1 ≤ m → ∀ f : L κX (m • D), InSweep κX (WX m) f →
        divisorOf (γ m f : Y.functionField) + m • D.map Φ = (divisorOf (f : X.functionField) + m • D).map Φ) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : IsNormal Y := isNormal_of_isNormalScheme hY.normal
  have hκX := hX.const
  have hκY := hY.const
  obtain ⟨K, _, _, fX, hfX⟩ := hX.projective
  haveI : FiniteDimensional κX (L κX ((1 : ℕ) • D)) :=
    finiteDimensional_L hX.normal fX hfX κX hκX (hD.smul le_rfl)
  obtain ⟨σ, ψ1, hψ1b, hψ1s⟩ :=
    exists_psi κX κY hκX hκY hX hY hΦ hD WX hWX WY hWY (m := 1) le_rfl
  have hex : ∀ m : ℕ, ∃ g : L κX (m • D) →ₛₗ[(σ : κX →+* κY)] L κY (m • D.map Φ),
      Function.Bijective g ∧
      (∀ v : Fin m → L κX ((1 : ℕ) • D),
        ((g (prodL κX v) : L κY (m • D.map Φ)) : Y.functionField) =
          ∏ i, ((ψ1 (v i) : L κY ((1 : ℕ) • D.map Φ)) : Y.functionField)) ∧
      (1 ≤ m → ∀ f : L κX (m • D), InSweep κX (WX m) f →
        divisorOf (g f : Y.functionField) + m • D.map Φ =
          (divisorOf (f : X.functionField) + m • D).map Φ) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨g, hg, hgc⟩ := exists_gamma_zero κX κY hκX hκY D (D.map Φ) σ
      refine ⟨g, hg, fun v => ?_, fun h => absurd h (by omega)⟩
      rw [hgc (prodL κX v) 1 (by simp [coe_prodL])]
      simp
    · obtain ⟨σm, ψm, hψmb, hψms⟩ :=
        exists_psi κX κY hκX hκY hX hY hΦ hD WX hWX WY hWY hm
      obtain ⟨hσm, c, hc0, hc⟩ := sigma_eq_and_scaling κX κY hκX hκY hΦ
        (by have := hWX.rank 1 le_rfl; omega) hm hψ1b.1 hψmb.1 (WX 1) (WX m)
        (fun f hf hψ hs => hψ1s f hf hs hψ) (fun f hf hψ hs => hψms f hf hs hψ)
        (hWX.sums m hm)
      have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc0
      let g : L κX (m • D) →ₛₗ[(σ : κX →+* κY)] L κY (m • D.map Φ) :=
        { toFun := fun x => c⁻¹ • ψm x
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun a x => by
            change c⁻¹ • ψm (a • x) = σ a • (c⁻¹ • ψm x)
            rw [map_smulₛₗ]
            change c⁻¹ • (σm a • ψm x) = _
            rw [hσm a, smul_comm] }
      have hg : ∀ x, g x = c⁻¹ • ψm x := fun x => rfl
      have hgne : ∀ f : L κX (m • D), f ≠ 0 → g f ≠ 0 := fun f hf => by
        rw [hg]
        exact smul_ne_zero hcinv fun h => hf (hψmb.1 (h.trans (map_zero ψm).symm))
      refine ⟨g, ⟨fun x y hxy => hψmb.1 ?_, fun y => ?_⟩, fun v => ?_, fun _ f hf => ?_⟩
      · rw [hg, hg] at hxy
        exact smul_right_injective _ hcinv hxy
      · obtain ⟨x, hx⟩ := hψmb.2 (c • y)
        exact ⟨x, by rw [hg, hx, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
      · rw [hg, Submodule.coe_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      · have hmk : Projectivization.mk κY (ψm f) (fun h => hgne f hf.1 (by
            rw [hg, h, smul_zero])) = Projectivization.mk κY (g f) (hgne f hf.1) := by
          rw [Projectivization.mk_eq_mk_iff']
          exact ⟨c, by rw [hg, smul_smul, mul_inv_cancel₀ hc0, one_smul]⟩
        have hψf : ψm f ≠ 0 := fun h => hgne f hf.1 (by rw [hg, h, smul_zero])
        exact (projMap_mk κX κY hκX hκY hΦ (m • D) f hf.1 (g f) (hgne f hf.1)).1
          ((hψms f hf.1 hf.2 hψf).trans hmk)
  choose γ hγ using hex
  refine ⟨σ, γ, fun m => (hγ m).1, fun m n f g h => ?_, fun m hm f hf => (hγ m).2.2 hm f hf⟩
  exact mul_compat κX κY hgen σ γ (fun x => ((ψ1 x : L κY ((1 : ℕ) • D.map Φ)) : Y.functionField))
    (fun m v => (hγ m).2.1 v) m n f g

end KLOS

end
