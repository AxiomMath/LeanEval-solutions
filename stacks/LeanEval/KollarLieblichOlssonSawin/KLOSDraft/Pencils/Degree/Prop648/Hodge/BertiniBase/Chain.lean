module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.StepGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.ChainStep

set_option maxSynthPendingDepth 3

/-!
# The Bertini chain with base curve (assembly of leaf 1)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

theorem integralComponentAt_generic_GI [CharZero k] (hX : NPVar X k f) :
    KLOS.Bertini.Tuple.GI f (Stacks.Chow.integralComponentAt (genericPoint X)) := by
  haveI := hX.irreducible
  haveI : GeometricallyIrreducible f := KLOS.Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar hX
  have : Stacks.Chow.integralComponentAt (genericPoint X) = ⊥ := by
    unfold Stacks.Chow.integralComponentAt
    have h : TopologicalSpace.Closeds.closure ({genericPoint X} : Set X) = ⊤ :=
      TopologicalSpace.Closeds.ext (by simpa using (genericPoint_spec X).def)
    rw [h, Scheme.IdealSheafData.vanishingIdeal_top, AlgebraicGeometry.Scheme.nilradical_eq_bot]
  rw [this]
  exact KLOS.Bertini.Tuple.GI.bot

open Stacks.SheafOfModules.Invertible (tensorPower) in
/-- **Leaf 1 (Bertini with base curve, sequential).**  Choose `m ≫ 0` and `s_0,…,s_{d-2}` in
`V_m(closure z) ⊆ Γ(H^m)` one after the other, each general for the previous cut
(`bertini_step_uniform` with base `closure z` of dimension `1 ≤ dim D - 2`, and
`S16.geomReduced_general_at`). -/
theorem bertini_base_chain [CharZero k] (d : ℕ) (hd2 : 2 ≤ d)
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) (hX : NPVar X k f)
    (H : Inv X) (hH : Scheme.Modules.IsAmple X H.1) (z : X) (hz : height z = 1) :
    ∃ (m : ℕ) (L : Inv X) (_ : Nonempty (L.1 ≅ tensorPower X.presheaf X.ringCatSheaf.2 H.1 (m : ℤ)))
      (s : Fin (d - 1) → Γ(L.1, ⊤)) (w : ℕ → X),
      1 ≤ m ∧ (∀ i, closure {z} ⊆ zeroSupp L.1 (s i)) ∧ CutChain L.1 d s w ∧
      GeometricallyIrreducible ((Stacks.Chow.integralComponentAt (w (d - 1))).subschemeι ≫ f) := by
  haveI : IsProper f := hX.isProper
  haveI : Infinite k := CharZero.infinite k
  haveI : LocallyOfFiniteType f := inferInstance
  have hL' : Stacks.Ample.IsAmple X H.1 := (Stacks.AmpleBridge.isAmple_iff_isAmple X H.1).2 hH
  set P : Set X := {z} with hPdef
  have hPb : topologicalKrullDim (closure P) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    rw [hPdef, topologicalKrullDim_closure_singleton_eq_height, hz]; simp
  obtain ⟨n₀, hn₀⟩ := KLOS.Bertini.Step.exists_goodDeg f H.1 hL' P
  obtain ⟨m, hmm⟩ : ∃ m : ℕ, max n₀ 1 ≤ (m : ℤ) :=
    ⟨(max n₀ 1).toNat, Int.self_le_toNat _⟩
  have hm1 : 1 ≤ m := by have := le_trans (le_max_right _ _) hmm; omega
  have hm := hn₀ m (le_trans (le_max_left _ _) hmm)
  haveI : FiniteDimensional k (KLOS.Bertini.Step.VS f H.1 P (m : ℤ)) :=
    GoodTuple.finiteDimensional_VS P (m : ℤ)
  have hLm : Scheme.Modules.IsAmple X (Stacks.Ample.tensorPowModule X H.1 (m : ℤ)) := by
    have h1 := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X H.1).mp hH
    have h2 := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H.1 m (by omega) h1
    exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).mpr h2
  haveI : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X H.1 (m : ℤ)) :=
    Stacks.Ample.isInvertibleModule_tensorPowModule X H.1 (m : ℤ)
  let Z : ℕ → (KLOS.Bertini.Step.VS f H.1 P (m : ℤ)) → Set X := fun i y =>
    KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X H.1 (m : ℤ)) (KLOS.Bertini.sec y)
  have key : ∀ c : ℕ, c ≤ d - 1 → ∃ (t : ℕ → KLOS.Bertini.Step.VS f H.1 P (m : ℤ)) (w : ℕ → X),
      w 0 = genericPoint X ∧
      (∀ j, j ≤ c → height (w j) = ((d + 1 - j : ℕ) : ℕ∞) ∧
        closure {w j} = ⋂ (i : ℕ) (_ : i < j), Z i (t i)) ∧
      (∀ j, j < c →
        ∃ ξ : (cutDivisor (Stacks.Ample.tensorPowModule X H.1 (m : ℤ))
            (KLOS.Bertini.sec (t j)) (w j)).subscheme,
          ((cutDivisor (Stacks.Ample.tensorPowModule X H.1 (m : ℤ))
              (KLOS.Bertini.sec (t j)) (w j)).subschemeι ≫
            (Stacks.Chow.integralComponentAt (w j)).subschemeι) ξ = w (j + 1) ∧
          IsField ((cutDivisor (Stacks.Ample.tensorPowModule X H.1 (m : ℤ))
            (KLOS.Bertini.sec (t j)) (w j)).subscheme.presheaf.stalk ξ)) ∧
      KLOS.Bertini.Tuple.GI f (Stacks.Chow.integralComponentAt (w c)) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ => genericPoint X, rfl, ?_, fun j hj => absurd hj (by omega),
        integralComponentAt_generic_GI f hX⟩
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨?_, ?_⟩
      · have h1 := topologicalKrullDim_closure_singleton_eq_height (genericPoint X)
        have h2 : closure ({genericPoint X} : Set X) = Set.univ := (genericPoint_spec X).def
        have h3 : topologicalKrullDim (Set.univ : Set X) = ((d + 1 : ℕ) : WithBot ℕ∞) :=
          (KLOS.topologicalKrullDim_eq_of_homeomorph (Homeomorph.Set.univ X)).trans hdX
        rw [h2, h3] at h1
        exact (WithBot.coe_injective (h1.symm.trans (by rfl)))
      · rw [(genericPoint_spec X).def]
        ext x
        simp
    | succ c ih =>
      intro hc
      obtain ⟨t, w, h0, hj, hf, hGI⟩ := ih (by omega)
      obtain ⟨y, wn, hhn, hwz, hcl, hGIn, hfield⟩ := chain_step f H.1 hL' P 1 hPb (m : ℤ) hm hLm
        (w c) (d + 1 - c) (hj c le_rfl).1 (by omega) hGI
      refine ⟨Function.update t c y, Function.update w (c + 1) wn, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact h0
      · intro j hjc
        rcases Nat.lt_or_ge j (c + 1) with hlt | hge
        · have hne : j ≠ c + 1 := by omega
          rw [Function.update_of_ne hne]
          refine ⟨(hj j (by omega)).1, ?_⟩
          rw [(hj j (by omega)).2]
          ext x
          simp only [Set.mem_iInter]
          refine forall_congr' fun i => forall_congr' fun hi => ?_
          rw [Function.update_of_ne (by omega)]
        · have hjc' : j = c + 1 := by omega
          subst hjc'
          rw [Function.update_self]
          refine ⟨?_, ?_⟩
          · rw [hhn, show d + 1 - c - 1 = d + 1 - (c + 1) by omega]
          · rw [hcl, (hj c le_rfl).2]
            ext x
            simp only [Set.mem_inter_iff, Set.mem_iInter]
            constructor
            · rintro ⟨h1, h2⟩ i hi
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
              · have := h1 i hlt
                rwa [Function.update_of_ne (by omega)]
              · rwa [Function.update_self]
            · intro h
              refine ⟨fun i hi => ?_, ?_⟩
              · have := h i (by omega)
                rwa [Function.update_of_ne (by omega)] at this
              · have := h c (by omega)
                rwa [Function.update_self] at this
      · intro j hjc
        rcases Nat.lt_or_ge j c with hlt | hge
        · have e1 : Function.update t c y j = t j := Function.update_of_ne (by omega) _ _
          have e2 : Function.update w (c + 1) wn j = w j := Function.update_of_ne (by omega) _ _
          have e3 : Function.update w (c + 1) wn (j + 1) = w (j + 1) :=
            Function.update_of_ne (by omega) _ _
          rw [e1, e2, e3]
          exact hf j hlt
        · have hjc' : j = c := by omega
          subst hjc'
          have e2 : Function.update w (j + 1) wn j = w j := Function.update_of_ne (by omega) _ _
          rw [Function.update_self, e2, Function.update_self]
          exact hfield
      · rw [Function.update_self]; exact hGIn
  obtain ⟨t, w, h0, hj, hf, hGI⟩ := key (d - 1) le_rfl
  refine ⟨m, ⟨Stacks.Ample.tensorPowModule X H.1 (m : ℤ), inferInstance⟩,
    ⟨(Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X H.1 (m : ℤ)).symm⟩,
    fun i => KLOS.Bertini.sec (t i.val), w, hm1, ?_, ?_, ?_⟩
  · intro i
    have hzP : z ∈ KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X H.1 (m : ℤ))
        (KLOS.Bertini.sec (t i.val)) :=
      KLOS.Bertini.Tuple.Proved.mem_zeroLocus_of_mem_VS f H.1 P (m : ℤ) (t i.val) z rfl
    exact closure_minimal (Set.singleton_subset_iff.2 hzP)
      (Stacks.Chow.zeroSchemeOfSection X _ _).support.isClosed
  · refine ⟨h0, fun j hjd => (hj j hjd).1, fun j hjd => ?_, fun j hjd => hf j hjd⟩
    rw [(hj j hjd).2]
    ext x
    simp only [Tj, Set.mem_iInter]
    constructor
    · intro h i hi
      exact h i.val hi
    · intro h i hi
      exact h ⟨i, by omega⟩ hi
  · exact hGI
end KLOS.P648.Hodge

end
