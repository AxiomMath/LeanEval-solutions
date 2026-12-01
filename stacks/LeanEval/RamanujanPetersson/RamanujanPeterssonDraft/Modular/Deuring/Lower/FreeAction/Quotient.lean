module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Defs
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.VeluDescent
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.GalStable
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.GeomKer
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

set_option maxSynthPendingDepth 3

/-!
# L-P3: the Vélu quotient `E/G` over `F`, in short Weierstrass form

For a finite subgroup `G ⊆ E(Ω)` of order prime to `p`, stable under the Frobenius endomorphism
(= under `Gal(Ω/F)`, every point of `G` being defined over a finite extension), the Vélu quotient
`E/G` (TauCeti `Isogeny/Velu/*`, applied over a finite extension `F_{q^k} ⊇ F(G)` where `G ⊆ E(F_{q^k})`)
has a `Gal`-fixed model: Galois descent of the isogeny (`Isogeny.existsUnique_map_eq_iff_galoisFixed`)
produces an `F`-curve and an `F`-isogeny with geometric kernel `G`; `p ≥ 5` gives a short model.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti Waterhouse
open scoped WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- **Node L-P3.** -/
theorem exists_quotient (hp5 : 5 ≤ p) (h2 : (2 : F) ≠ 0) (x : F × F) (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0)
    [(shortW x.1 x.2).IsElliptic]
    (G : AddSubgroup (GeomPt (shortW x.1 x.2))) (hGfin : Finite G)
    (hGp : (Nat.card G).Coprime p)
    (hG : ∀ P ∈ G, act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine)) P ∈ G) :
    ∃ (y : F × F) (hy : 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0)
      (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine),
      letI := shortW_isElliptic (F := F) h2 y.1 y.2 hy
      geomKer φ = G ∧ φ.degree = Nat.card G := by
  classical
  haveI : CharP F p := by
    rcases ‹ExpChar F p› with _ | ⟨_, hc⟩
    · exact absurd (Fact.out : Nat.Prime 1) Nat.not_prime_one
    · assumption
  have h3 : (3 : F) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : F) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff F p 3).1 h')
    omega
  let Φ : AddSubgroup ((shortW x.1 x.2)⁄(AlgebraicClosure F)).toAffine.Point := G
  haveI : Finite Φ := hGfin
  have hΦ : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ P ∈ Φ,
      Multiplicative.toAdd ((shortW x.1 x.2).pointGaloisAction σ) P ∈ Φ := fun σ =>
    galois_stable_of_frob_stable (p := p) (shortW x.1 x.2) G hG σ
  obtain ⟨V₀, hV₀, ψ, hdeg, hinsep, hker⟩ :=
    exists_velu_descent (K := AlgebraicClosure F) (shortW x.1 x.2) Φ hΦ
  -- short Weierstrass model of `V₀`
  haveI : Invertible (2 : F) := invertibleOfNonzero h2
  haveI : Invertible (3 : F) := invertibleOfNonzero h3
  haveI hS : (V₀.toShortNF • V₀).IsShortNF := V₀.toShortNF_spec
  haveI := hV₀
  set C := V₀.toShortNF with hC
  set a := (C • V₀).a₄ with ha
  set b := (C • V₀).a₆ with hb
  have hCV : C • V₀ = shortW a b := by
    ext <;> simp [shortW, ha, hb]
  haveI hE : (C • V₀).IsElliptic := inferInstance
  have hy : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, shortW]
      ring
    have hunit : IsUnit (shortW a b).Δ := by rw [← hCV]; exact hE.isUnit
    rw [hΔ] at hunit
    intro h0
    rw [h0, mul_zero] at hunit
    exact not_isUnit_zero hunit
  haveI hEy : (shortW a b).IsElliptic := shortW_isElliptic h2 a b hy
  let θ : Isogeny V₀.toAffine (shortW a b).toAffine :=
    Isogeny.variableChangeIsogeny (C := C) hCV
  have hθ : θ.degree = 1 := Isogeny.degree_variableChangeIsogeny C hCV
  haveI : Algebra.IsSeparable ψ.fieldPullback.fieldRange
      (shortW x.1 x.2).toAffine.FunctionField :=
    (Isogeny.inseparableDegree_eq_one_iff_isSeparable ψ).1 hinsep
  haveI : Algebra.IsSeparable (ψ.map (algebraMap F (AlgebraicClosure F))).fieldPullback.fieldRange
      ((shortW x.1 x.2).toAffine.map (algebraMap F (AlgebraicClosure F))).FunctionField :=
    Isogeny.isSeparable_map ψ _
  have hgk : geomKer ψ = G := by
    ext P
    rw [mem_geomKer_iff ψ P, hker]
    exact AddSubgroup.mem_map_iff_mem
      (WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        ((shortW x.1 x.2)⁄(AlgebraicClosure F)).toAffine).injective
  refine ⟨(a, b), hy, θ.comp ψ, ?_⟩
  show geomKer (θ.comp ψ) = G ∧ (θ.comp ψ).degree = Nat.card G
  refine ⟨?_, ?_⟩
  · rw [geomKer_comp_of_degree_one ψ θ hθ, hgk]
  · rw [Isogeny.degree_comp, hθ, one_mul, hdeg]
    rfl

end RamanujanPetersson
