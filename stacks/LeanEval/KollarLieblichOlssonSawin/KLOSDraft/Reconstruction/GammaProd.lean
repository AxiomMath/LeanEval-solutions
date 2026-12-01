module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.GammaGlue

set_option maxSynthPendingDepth 3

/-!
# Divisor identity for products of sections

Part of the reconstruction of the field isomorphism from a homeomorphism `Φ : X ≃ₜ Y` preserving
principal divisors (KLOS §4.2). We show that if `ψ₁` and `ψₘ` are semilinear injective maps
representing `Φ` on `L(D)` and `L(mD)` through the projectivizations, then `ψₘ` of a product of
`m` sections of `L(D)` is proportional to the product of their `ψ₁`-images.

## Main results
* `KLOS.psi_prod_proportional` : `ψₘ (∏ vᵢ) = c • ∏ ψ₁ (vᵢ)` for some constant `c ∈ κY`
  (the computation `Φₘ (Σₘ D) = Σ_Y Φ D_i` of KLOS 4.2.6).

## References
* [Kollár–Lieblich–Olsson–Sawin, *Topological reconstruction theorems for varieties*, §4.2]
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y]

section Prod


variable [IsNormal X] [IsNormal Y] (κX κY : Type u) [Field κX] [CharZero κX]
  [Algebra κX X.functionField] [Field κY] [CharZero κY] [Algebra κY Y.functionField]
  (hκX : IsConstantField X κX) (hκY : IsConstantField Y κY)
  {Φ : X ≃ₜ Y} (hΦ : PreservesPrincipal Φ) {D : Div X}

/-- The divisor identity for a product of sections (the computation `Φ_m (Σ_m D) = Σ_Y Φ D_i`
in KLOS 4.2.6): if `ψ₁` represents `Φ₁` at the factors and `ψₘ` represents `Φₘ` at the product,
then `ψₘ (∏ vᵢ)` is a multiple of `∏ ψ₁ (vᵢ)`. -/
theorem psi_prod_proportional {m : ℕ} {σ1 σm : κX ≃+* κY}
    {ψ1 : L κX ((1:ℕ) • D) →ₛₗ[(σ1 : κX →+* κY)] L κY ((1:ℕ) • D.map Φ)} (hψ1 : Function.Injective ψ1)
    {ψm : L κX (m • D) →ₛₗ[(σm : κX →+* κY)] L κY (m • D.map Φ)} (hψm : Function.Injective ψm)
    (W1 : Set (Submodule κX (L κX ((1:ℕ) • D)))) (Wm : Set (Submodule κX (L κX (m • D))))
    (hs1 : ∀ (f : L κX ((1:ℕ) • D)) (hf : f ≠ 0) (hψ : ψ1 f ≠ 0), (∃ l ∈ W1, f ∈ l) →
      projMap κX κY hκX hκY hΦ ((1:ℕ) • D) (Projectivization.mk κX f hf) =
        Projectivization.mk κY (ψ1 f) hψ)
    (hsm : ∀ (f : L κX (m • D)) (hf : f ≠ 0) (hψ : ψm f ≠ 0), (∃ l ∈ Wm, f ∈ l) →
      projMap κX κY hκX hκY hΦ (m • D) (Projectivization.mk κX f hf) =
        Projectivization.mk κY (ψm f) hψ)
    (v : Fin m → L κX ((1:ℕ) • D)) (hv : ∀ i, v i ≠ 0 ∧ ∃ l ∈ W1, v i ∈ l)
    (hP : ∃ l ∈ Wm, (⟨∏ i, (v i : X.functionField), prod_mem_L' κX _ fun i => (v i).2⟩ :
      L κX (m • D)) ∈ l) :
    ∃ c : κY, ((ψm ⟨∏ i, (v i : X.functionField), prod_mem_L' κX _ fun i => (v i).2⟩ :
        L κY (m • D.map Φ)) : Y.functionField) =
      c • ∏ i, ((ψ1 (v i) : L κY ((1:ℕ) • D.map Φ)) : Y.functionField) := by
  classical
  set P : L κX (m • D) := ⟨∏ i, (v i : X.functionField), prod_mem_L' κX _ fun i => (v i).2⟩ with hPdef
  have hv0 : ∀ i, ((v i : L κX ((1:ℕ) • D)) : X.functionField) ≠ 0 := fun i h =>
    (hv i).1 (Subtype.ext h)
  have hψv0 : ∀ i, ((ψ1 (v i) : L κY ((1:ℕ) • D.map Φ)) : Y.functionField) ≠ 0 := fun i h =>
    (hv i).1 (hψ1 (by simpa using Subtype.ext h))
  have hP0 : P ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    simp only [hPdef, ZeroMemClass.coe_zero] at this
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hv0 i) this
  set Q : L κY (m • D.map Φ) := ⟨∏ i, ((ψ1 (v i) : L κY ((1:ℕ) • D.map Φ)) : Y.functionField),
    prod_mem_L' κY _ fun i => (ψ1 (v i)).2⟩ with hQdef
  have hQ0 : Q ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    simp only [hQdef, ZeroMemClass.coe_zero] at this
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hψv0 i) this
  have hdiv1 : ∀ i, divisorOf ((ψ1 (v i) : L κY ((1:ℕ) • D.map Φ)) : Y.functionField) +
      ((1:ℕ) • D).map Φ =
        (divisorOf ((v i : L κX ((1:ℕ) • D)) : X.functionField) + (1:ℕ) • D).map Φ := by
    intro i
    have hψne : ψ1 (v i) ≠ 0 := fun h => (hv i).1 (hψ1 (by simpa using h))
    exact (projMap_mk κX κY hκX hκY hΦ ((1:ℕ) • D) (v i) (hv i).1 (ψ1 (v i)) hψne).1
      (hs1 _ (hv i).1 hψne (hv i).2)
  have hdivQ : divisorOf (Q : Y.functionField) + (m • D).map Φ =
      (divisorOf (P : X.functionField) + m • D).map Φ := by
    have hQc : (Q : Y.functionField) = ∏ i, ((ψ1 (v i) : L κY ((1:ℕ) • D.map Φ)) :
        Y.functionField) := by rw [hQdef]
    have hPc : (P : X.functionField) = ∏ i, ((v i : L κX ((1:ℕ) • D)) : X.functionField) := by
      rw [hPdef]
    have e1 : divisorOf (Q : Y.functionField) = ∑ i, divisorOf
        ((ψ1 (v i) : L κY ((1:ℕ) • D.map Φ)) : Y.functionField) := by
      rw [hQc]; exact divisorOf_prod _ _ fun i _ => hψv0 i
    have e2 : divisorOf (P : X.functionField) = ∑ i, divisorOf ((v i : L κX ((1:ℕ) • D)) :
        X.functionField) := by rw [hPc]; exact divisorOf_prod _ _ fun i _ => hv0 i
    have e3 : ∀ E : Div X, m • E = ∑ _i : Fin m, ((1:ℕ) • E) := fun E => by simp
    have e4 : (m • D).map Φ = ∑ _i : Fin m, ((1:ℕ) • D).map Φ := by
      rw [← Div.map_sum, ← e3]
    rw [e1, e4, e2, e3 D, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Div.map_sum]
    exact Finset.sum_congr rfl fun i _ => hdiv1 i
  have hmk : projMap κX κY hκX hκY hΦ (m • D) (Projectivization.mk κX P hP0) =
      Projectivization.mk κY Q hQ0 := (projMap_mk κX κY hκX hκY hΦ (m • D) P hP0 Q hQ0).2 hdivQ
  have hψP : ψm P ≠ 0 := fun h => hP0 (hψm (by simpa using h))
  have hmk2 := hsm P hP0 hψP hP
  rw [hmk2] at hmk
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' κY _ _ _ _).1 hmk
  refine ⟨a, ?_⟩
  rw [← ha, Submodule.coe_smul, hQdef]

end Prod

end KLOS

end
