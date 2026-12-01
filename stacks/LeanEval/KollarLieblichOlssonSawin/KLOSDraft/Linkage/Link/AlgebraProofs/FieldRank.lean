module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.QRank
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.Specialize
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.AlgebraProofs.NumberFieldCore

set_option maxSynthPendingDepth 3

/-!
# `K^×/k^×` has infinite `ℚ`-rank (6.2.8, field form, characteristic `0`)
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KLOS.Link.FR

theorem exists_two_embeddings {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]
    [Module.Finite k K] (h : ¬ Function.Surjective (algebraMap k K)) :
    ∃ σ₁ σ₂ : K →ₐ[k] AlgebraicClosure k, σ₁ ≠ σ₂ := by
  have hfr : 1 < Module.finrank k K := by
    by_contra h1
    have h2 : Module.finrank k K = 1 := le_antisymm (not_lt.1 h1) Module.finrank_pos
    apply h
    have h3 := Subalgebra.bot_eq_top_of_finrank_eq_one h2
    intro x
    have hx : x ∈ (⊤ : Subalgebra k K) := trivial
    rw [← h3] at hx
    exact Algebra.mem_bot.1 hx
  have := AlgHom.card k K (AlgebraicClosure k)
  rw [← this] at hfr
  obtain ⟨σ₁, σ₂, hne⟩ := Fintype.one_lt_card_iff.1 hfr
  exact ⟨σ₁, σ₂, hne⟩

theorem not_finite {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]
    [Module.Finite k K] (h : ¬ Function.Surjective (algebraMap k K)) :
    ¬ Module.Finite ℚ
      (ℚ ⊗[ℤ] Additive (Kˣ ⧸ (Units.map (algebraMap k K : k →* K)).range)) := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  apply QR.not_finite_of_injective_pi
  intro m
  obtain ⟨σ₁, σ₂, hne⟩ := exists_two_embeddings h
  obtain ⟨β, hβ⟩ : ∃ β, σ₁ β ≠ σ₂ β := by
    by_contra hcon
    push Not at hcon
    exact hne (AlgHom.ext hcon)
  obtain ⟨F, _, _, a', b', hab', htr⟩ :=
    Spec.exists_numberField (AlgebraicClosure k) (σ₁ β) (σ₂ β) hβ
  obtain ⟨c, hc, hind⟩ := NF.exists_independent F a' b' hab' m
  have hcK : ∀ i, β - (c i : K) ≠ 0 := by
    intro i hi
    apply hβ
    have : β = (c i : K) := sub_eq_zero.1 hi
    rw [this, map_ratCast, map_ratCast]
  let x : Fin m → Kˣ := fun i => Units.mk0 (β - c i) (hcK i)
  let y : Fin m → Additive (Kˣ ⧸ (Units.map (algebraMap k K : k →* K)).range) :=
    fun i => Additive.ofMul (QuotientGroup.mk (x i))
  let Φ : (Fin m → ℤ) →+ Additive (Kˣ ⧸ (Units.map (algebraMap k K : k →* K)).range) :=
    { toFun := fun e => ∑ i, e i • y i
      map_zero' := by simp
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib] }
  refine ⟨Φ, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro e he
  set U : Kˣ := ∏ i, x i ^ e i with hU
  have hΦ : Φ e = Additive.ofMul (QuotientGroup.mk U :
      Kˣ ⧸ (Units.map (algebraMap k K : k →* K)).range) := by
    simp [Φ, y, hU, ofMul_prod, ofMul_zpow, QuotientGroup.mk_prod, QuotientGroup.mk_zpow]
  rw [hΦ] at he
  have hU1 : U ∈ (Units.map (algebraMap k K : k →* K)).range := by
    rw [← QuotientGroup.eq_one_iff]
    exact he
  obtain ⟨l, hl⟩ := hU1
  have hlU : algebraMap k K (l : k) = (U : K) := by
    have := congrArg (fun z : Kˣ => (z : K)) hl
    simpa using this
  have hUval : (U : K) = ∏ i, (β - (c i : K)) ^ e i := by
    simp [hU, x, Units.coe_prod]
  have key : ∀ i : Fin m, (β - (c i : K)) ^ (e i).toNat =
      (β - (c i : K)) ^ e i * (β - (c i : K)) ^ (-e i).toNat := by
    intro i
    have hz := hcK i
    have h1 : (e i) + ((-e i).toNat : ℤ) = (e i).toNat := by omega
    rw [← zpow_natCast, ← zpow_natCast (β - (c i : K)) (-e i).toNat, ← zpow_add₀ hz, h1]
  have hKeq : ∏ i, (β - (c i : K)) ^ (e i).toNat =
      algebraMap k K l * ∏ i, (β - (c i : K)) ^ (-e i).toNat := by
    rw [Finset.prod_congr rfl (fun i _ => key i), Finset.prod_mul_distrib, ← hUval, hlU]
  have h1 := congrArg σ₁ hKeq
  have h2 := congrArg σ₂ hKeq
  simp only [map_prod, map_pow, map_sub, map_ratCast, map_mul, AlgHom.commutes] at h1 h2
  have hL : (∏ i, (σ₁ β - (c i : AlgebraicClosure k)) ^ (e i).toNat) *
      (∏ i, (σ₂ β - (c i : AlgebraicClosure k)) ^ (-e i).toNat) =
      (∏ i, (σ₂ β - (c i : AlgebraicClosure k)) ^ (e i).toNat) *
      (∏ i, (σ₁ β - (c i : AlgebraicClosure k)) ^ (-e i).toNat) := by
    rw [h1, h2]; ring
  have hF := htr m c _ _ hL
  have := hind _ _ (by simpa using hF)
  funext i
  have := congrFun this i
  simp only [Pi.zero_apply]
  omega

end KLOS.Link.FR

end
