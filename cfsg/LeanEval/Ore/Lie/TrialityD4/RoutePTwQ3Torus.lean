module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwQ3Base

/-!
# ³D₄(3) route P: centralisers of torus elements in weight filtrations

* `cent_UW`: a torus-type element `t` (character `χ`) with `χ α ≠ 1` on every root of weight `≥ 1`
  centralises no `y ≠ 1` of `UW L w 1` (weights at most `3`), by `UW.uw_layer` layer by layer.
* `conj_UW_of_wt_zero`: root elements of weight `0` normalise every `UW L w k` (`k ≥ 1`); hence so
  does the simple-root `SL₂` of a node of weight `0` (`psi_conj_UW`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core.Q3

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Adjoint CFSG.LeanEval.Ore.TrialityD4Core.UW
open scoped commutatorElement

variable {τ : Tag} {L : Type} [Field L]

theorem UW_eq_bot (w : (Fin τ.rank → ℤ) →+ ℤ) {k : ℤ} (hmax : ∀ α, IsRoot τ α → w α < k) :
    UW L w k = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun α hα => absurd hα.2 (not_le.2 (hmax α hα.1)))

/-- **Torus centraliser.** -/
theorem cent_UW [Finite L] (w : (Fin τ.rank → ℤ) →+ ℤ) (hmax : ∀ α, IsRoot τ α → w α ≤ 3)
    {t : adjointGroup τ L} {χ : (Fin τ.rank → ℤ) → L} (ht : IsTorusChar t χ)
    (hχ : ∀ α, IsRoot τ α → 1 ≤ w α → χ α ≠ 1) :
    ∀ y ∈ UW L w 1, t * y = y * t → y = 1 := by
  have key : ∀ n : ℕ, n ≤ 3 → ∀ y ∈ UW L w (4 - n), t * y = y * t → y = 1 := by
    intro n
    induction n with
    | zero =>
      intro _ y hy _
      rw [UW_eq_bot w (fun α hα => by have := hmax α hα; push_cast; omega)] at hy
      exact Subgroup.mem_bot.1 hy
    | succ n ih =>
      intro hn y hy hc
      have h1 : t * y * t⁻¹ * y⁻¹ ∈ UW L w ((4 - (n + 1 : ℕ) : ℤ) + 1) := by
        rw [show t * y * t⁻¹ * y⁻¹ = 1 by rw [hc]; group]; exact one_mem _
      have h2 := uw_layer (w := w) _ (by push_cast; omega) ht
        (fun α hα hw => hχ α hα (by rw [hw]; push_cast; omega)) y hy h1
      refine ih (by omega) y ?_ hc
      convert h2 using 2
      push_cast; ring
  exact key 3 le_rfl

theorem conj_UW_of_wt_zero (w : (Fin τ.rank → ℤ) →+ ℤ) {k : ℤ} (hk : 1 ≤ k)
    {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (h0 : w γ = 0) {x : adjointGroup τ L}
    (hx : x ∈ rootGroup (rootOperatorFamily τ) L γ) :
    ∀ n ∈ UW L w k, x * n * x⁻¹ ∈ UW L w k := by
  have : UW L w k ≤ (UW L w k).comap (MulAut.conj x).toMonoidHom := iSup₂_le fun δ hδ n hn => by
    change x * n * x⁻¹ ∈ UW L w k
    have e : x * n * x⁻¹ = (x * n * x⁻¹ * n⁻¹) * n := by group
    rw [e]
    refine (UW L w k).mul_mem ?_ (rootGroup_le_UW w hδ.2 hn)
    have hlin : LinIndepPair γ δ := by
      by_contra h
      rcases TagRoots.eq_or_eq_neg_of_not_linIndepPair hγ hδ.1 h with h' | h'
      · have := hδ.2; rw [← h', h0] at this; omega
      · have := hδ.2; rw [← neg_neg δ, ← h', map_neg, h0] at this; omega
    have key := commutator_mem_openCone_of_linIndepPair hγ hδ.1 hlin hx hn
    rw [commutatorElement_def] at key
    refine (iSup₂_le fun ε hε => ?_ : (⨆ ε ∈ openCone (adjDatum (rootOperatorFamily τ) L).roots
      γ δ, (adjDatum (rootOperatorFamily τ) L).rootGroup ε) ≤ UW L w k) key
    obtain ⟨-, a, b, -, hb, rfl⟩ := hε
    refine rootGroup_le_UW w ?_
    rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, h0]
    have := hδ.2
    have h2 : (1 : ℤ) ≤ b := by exact_mod_cast hb
    nlinarith
  exact fun n hn => this hn

theorem mem_normalizer_UW_of_wt_zero (w : (Fin τ.rank → ℤ) →+ ℤ) {k : ℤ} (hk : 1 ≤ k)
    {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) (h0 : w γ = 0) (c : L) :
    xPar (rootOperatorFamily τ) γ c ∈ Subgroup.normalizer (UW L w k : Set (adjointGroup τ L)) := by
  refine Subgroup.mem_normalizer_iff.2 fun n => ⟨conj_UW_of_wt_zero w hk hγ h0 (xPar_mem hγ c) n,
    fun h => ?_⟩
  have := conj_UW_of_wt_zero w hk hγ h0 (xPar_mem hγ (-c)) _ h
  rwa [← xPar_neg, show ∀ a b : adjointGroup τ L, a⁻¹ * (a * b * a⁻¹) * a⁻¹⁻¹ = b from
    fun a b => by group] at this

/-- the simple-root `SL₂` of a node of weight `0` normalises the filtration -/
theorem psi_mem_normalizer (w : (Fin τ.rank → ℤ) →+ ℤ) {k : ℤ} (hk : 1 ≤ k) (i : Fin τ.rank)
    (h0 : w (Pi.single i 1) = 0) (A : Matrix.SpecialLinearGroup (Fin 2) L) :
    psi τ L i A ∈ Subgroup.normalizer (UW L w k : Set (adjointGroup τ L)) := by
  have hle : (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) L)) ≤
      (Subgroup.normalizer (UW L w k : Set (adjointGroup τ L))).comap (psi τ L i) := by
    rw [← CFSG.LocalAnalysis.ComponentInitial.sl2_closure_upper_lower, Subgroup.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine Subgroup.mem_comap.2 ?_
      rw [show CFSG.LocalAnalysis.ComponentInitial.sl2Upper L c = uSL c from rfl, psi_uSL]; exact mem_normalizer_UW_of_wt_zero w hk (isRoot_single τ i) h0 c
    · refine Subgroup.mem_comap.2 ?_
      rw [show CFSG.LocalAnalysis.ComponentInitial.sl2Lower L c = vSL c from rfl, psi_vSL]
      exact mem_normalizer_UW_of_wt_zero w hk (isRoot_neg_single τ i) (by rw [map_neg, h0, neg_zero]) c
  exact hle (Subgroup.mem_top A)

end CFSG.LeanEval.Ore.TrialityD4Core.Q3
