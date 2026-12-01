module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeCov1
public import LeanEval.Ore.Lie.TwistedE6.G.Sl2Cov3
public import LeanEval.Ore.Lie.TwistedE6.G.Cov1FpfInst
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# ²E₆(3), node 1: fixed-point-freeness of the pure-`A₁` core sources (STUB; prover 224d8883)

`cov1_fpf`: `Cov1Fpf hθ (cov1f hfix) (srcComp 0 2)`, the seven pairs `(c₁, d₁)` of `Cov1Src.lean` combined with
the order-13 companion `c₃ = comp(x³ + 2x - 1)` (`c₀ = Π(c₁, c₃)` fixed-point-free on `NegRadN 1 1`,
`d₀ = Π(d₁, c₃⁻¹)` fixed-point-free on `RadN 1 1`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the (unique) ring hom `ZMod 3 →+* Apar θ j3` -/
@[expose] def cov1f (hfix : Nat.card (Apar θ j3) = 3) : ZMod 3 →+* Apar θ j3 :=
  (Classical.choice (ringEquiv_zmod3 hfix)).symm.toRingHom

open CFSG.LeanEval.Ore.ThreeFpf

theorem exists_alpha_card9 [Finite k] (hk : Nat.card k = 9) : ∃ α : k, α ^ 2 = α + 1 := by
  haveI : Fintype k := Fintype.ofFinite k
  haveI := charP_three_of_card hk
  have hcard : Fintype.card k % 4 ≠ 3 := by
    rw [← Nat.card_eq_fintype_card, hk]; norm_num
  obtain ⟨r, hr⟩ := FiniteField.isSquare_neg_one_iff.2 hcard
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  exact ⟨r - 1, by linear_combination (-1 : k) * hr - r * h3⟩

/-- **fpf of the seven source pairs.** -/
theorem cov1_fpf (hk : Nat.card k = 3 ^ 2) (hFr : ∀ c, θ c = c ^ 3)
    (hfix : Nat.card (Apar θ j3) = 3) : Cov1Fpf hθ (cov1f hfix) (srcComp (0 : k) 2) := by
  have hk9 : Nat.card k = 9 := by simpa using hk
  haveI := charP_three_of_card hk9
  obtain ⟨α, hα⟩ := exists_alpha_card9 hk9
  obtain ⟨E, -⟩ := exists_emb_of_alpha hk9 hα
  have hθ' := Emb.invol E hFr
  constructor
  · intro i
    fin_cases i
    exacts [cov1_fpfN0 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfN0 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfN3 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfN5 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfN7 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfN3 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfN9 E hFr hθ' (cov1f hfix) _ (by decide +kernel)]
  · intro i
    fin_cases i
    exacts [cov1_fpfP1 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfP2 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfP4 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfP6 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfP4 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfP8 E hFr hθ' (cov1f hfix) _ (by decide +kernel),
      cov1_fpfP10 E hFr hθ' (cov1f hfix) _ (by decide +kernel)]

end CFSG.LeanEval.Ore.TwistedE6Core
