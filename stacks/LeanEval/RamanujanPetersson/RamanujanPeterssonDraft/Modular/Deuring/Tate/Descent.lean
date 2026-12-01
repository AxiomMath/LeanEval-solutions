module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.Action
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.DescentSep
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.DescentGalois

set_option maxSynthPendingDepth 3

/-!
# Saturation: an endomorphism killing `E[N]` is divisible by `N` (node L10′-2)

Over `F̄` (separably closed, `N` invertible) `[N]` is separable with `#ker = N² = deg`, so by the
factorisation theorem (`Isogeny.existsUnique_comp_eq_iff_ker_le`) an endomorphism `ψ` with
`E[N] ⊆ ker ψ` is `γ̄ ∘ [N]` for a unique `γ̄`. Uniqueness makes `γ̄` Galois-invariant (`ψ` and
`[N]` are defined over `F`), so it descends (`Isogeny.existsUnique_map_eq_iff_galoisFixed`) to
`γ ∈ End_F(E)`, and `β = N • γ` by injectivity of base change (`Hom.map_inj`).
This replaces Tate's theorem: it is exactly the saturation `O/N ↪ End(E[N])`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

/-- right cancellation by a nonzero morphism. -/
theorem hom_comp_right_cancel {K : Type*} [Field K] {V : WeierstrassCurve.Affine K}
    [V.IsElliptic] {f : Hom V V} (hf : f ≠ 0) {g₁ g₂ : Hom V V}
    (h : g₁.comp f = g₂.comp f) : g₁ = g₂ := by
  have : (g₁ - g₂).comp f = 0 := by rw [Hom.sub_comp, h, sub_self]
  rcases Hom.comp_eq_zero_iff.1 this with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 hf

variable {F : Type*} [Field F] [Finite F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

/-- **L10′-2a** (over the algebraic closure, factorisation through `[N]`). -/
theorem exists_eq_comp_mulBy_of_torsion_le_ker
    (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) (hN : (N : AlgebraicClosure F) ≠ 0)
    (ψ : Hom (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))))
    (h : ∀ P : EPts W, N • P = 0 → ψ.pointMap P = 0) :
    ∃! γ : Hom (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))),
      ψ = γ.comp (((N : ℕ) : ℤ) • Hom.id _) := by
  have hN0 : ((N : ℕ) : ℤ) ≠ 0 := by
    intro h0
    apply hN
    have : N = 0 := by exact_mod_cast h0
    simp [this]
  obtain ⟨γ, hγ⟩ := exists_hom_comp_mulBy_eq (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
    N hN hN0 ψ h
  refine ⟨γ, hγ, fun γ' hγ' => ?_⟩
  have hne : (((N : ℕ) : ℤ) • Hom.id (W.toAffine.map (algebraMap F (AlgebraicClosure F)))) ≠ 0 := by
    rw [← ofIsogeny_mulByIntIsogenyOfNeZero' _ _ hN0]
    exact Hom.ofIsogeny_ne_zero _
  exact hom_comp_right_cancel hne (hγ'.symm.trans hγ)

/-- **Node L10′-2.** Saturation of `End_F(E)` in `End(E(F̄))` at `N`. -/
theorem exists_eq_nsmul_of_torsion_pointMap_eq_zero
    (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) (hN : (N : AlgebraicClosure F) ≠ 0)
    (β : Hom W.toAffine W.toAffine) (h : ∀ P : EPts W, N • P = 0 → endAct W β P = 0) :
    ∃ γ : Hom W.toAffine W.toAffine, β = N • γ := by
  have hN0 : ((N : ℕ) : ℤ) ≠ 0 := by
    intro h0
    apply hN
    have : N = 0 := by exact_mod_cast h0
    simp [this]
  obtain ⟨γK, hγK, -⟩ := exists_eq_comp_mulBy_of_torsion_le_ker W N hN
    (β.map (algebraMap F (AlgebraicClosure F))) (fun P hP => by
      rw [← endAct_apply]; exact h P hP)
  obtain ⟨γ, hγ⟩ := exists_hom_map_eq_of_comp_mulBy W ((N : ℕ) : ℤ) hN0 β γK hγK
  refine ⟨γ, Hom.map_injective (algebraMap F (AlgebraicClosure F)) ?_⟩
  show β.map (algebraMap F (AlgebraicClosure F)) = (N • γ).map (algebraMap F (AlgebraicClosure F))
  rw [hγK, ← hγ, ← natCast_zsmul γ N, Hom.map_zsmul, Hom.comp_zsmul, Hom.comp_id]

end RamanujanPetersson
