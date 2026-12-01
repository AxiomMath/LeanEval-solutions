module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs

set_option maxSynthPendingDepth 3

/-!
# `dim T ≤ 0` for `T = Z(t) ∩ V` (book 8.9.6)

`A ∩ V` is a proper closed subset of the irreducible curve `A`, hence of dimension `≤ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.CoreProof

section TopAux

attribute [local instance] specializationOrder in
/-- A sober `T0` space in which every specialization is an equality-in-both-directions
(i.e. every point is both closed and generic) has dimension `≤ 0`. -/
theorem topologicalKrullDim_le_zero_of_specializes {T : Type*} [TopologicalSpace T]
    [QuasiSober T] [T0Space T] (key : ∀ w w' : T, w' ⤳ w → w ⤳ w') :
    topologicalKrullDim T ≤ 0 := by
  unfold topologicalKrullDim
  refine krullDim_nonpos_iff_forall_isMax.mpr fun Z => ?_
  rw [← OrderIso.isMax_apply (irreducibleSetEquivPoints (α := T))]
  intro w' hw
  exact key _ _ hw

end TopAux

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

variable (hX : NPVar X k f) (d : ℕ) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
  (M : Fin d → X.Modules) [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (M j)]
  (t : ∀ j, Γ(M j, ⊤)) (a : X) (ha : height a = 1)
  (hset : ⋂ j, zeroSupp (M j) (t j) = closure {a})
  (hreg : ∀ x ∈ closure {a}, IsRegPt x) (h : X) (hh : coheight h = 1)
  (hpr : ¬ closure {a} ⊆ closure {h})

include ha hset hh hpr in
theorem commonZero_comap_dim_le_zero :
    topologicalKrullDim
      ((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).subscheme ≤ 0 := by
  -- the points of `T` map into `A ∩ V`
  have hsupp : ∀ w : ((commonZero M t).comap
      (Stacks.Chow.integralComponentAt h).subschemeι).subscheme,
      ((((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
        (Stacks.Chow.integralComponentAt h).subschemeι) w) ∈ closure {a} ∩ closure {h} := by
    intro w
    refine ⟨?_, ?_⟩
    · have h1 : (((commonZero M t).comap
          (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι w) ∈
          (((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).support :
            Set _) := by
        rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨w, rfl⟩
      rw [Scheme.IdealSheafData.support_comap] at h1
      have h2 : (Stacks.Chow.integralComponentAt h).subschemeι
          (((commonZero M t).comap
          (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι w) ∈
          ((commonZero M t).support : Set X) := h1
      rw [← hset]
      refine Set.mem_iInter.mpr fun j => ?_
      have hle : Stacks.Chow.zeroSchemeOfSection X (M j) (t j) ≤ commonZero M t := le_iSup (fun j => Stacks.Chow.zeroSchemeOfSection X (M j) (t j)) j
      exact Scheme.IdealSheafData.support_antitone hle h2
    · have h1 : (((commonZero M t).comap
          (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
          (Stacks.Chow.integralComponentAt h).subschemeι) w ∈
          Set.range (Stacks.Chow.integralComponentAt h).subschemeι := ⟨_, rfl⟩
      rw [Scheme.IdealSheafData.range_subschemeι,
        Stacks.Chow.coe_support_integralComponentAt] at h1
      exact h1
  -- every point of `T` is maximal (and minimal) in the specialization order
  have hinj := (((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
    (Stacks.Chow.integralComponentAt h).subschemeι).injective
  have key : ∀ w w' : ((commonZero M t).comap
      (Stacks.Chow.integralComponentAt h).subschemeι).subscheme, w' ⤳ w → w ⤳ w' := by
    intro w w' hw
    have h1 := hw.map (((commonZero M t).comap
      (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
      (Stacks.Chow.integralComponentAt h).subschemeι).continuous
    by_cases heq : (((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
        (Stacks.Chow.integralComponentAt h).subschemeι) w' =
        (((commonZero M t).comap (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
        (Stacks.Chow.integralComponentAt h).subschemeι) w
    · rw [hinj heq]
    · exfalso
      letI : PartialOrder X := Scheme.specializationPartialOrder X
      obtain ⟨hya, hyh⟩ := hsupp w'
      have hay : a ⤳ _ := specializes_iff_mem_closure.mpr hya
      have hne : a ≠ (((commonZero M t).comap
          (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
          (Stacks.Chow.integralComponentAt h).subschemeι) w' := by
        rintro hEq
        rw [← hEq] at hyh
        exact hpr (closure_minimal (by simpa using hyh) isClosed_closure)
      have hlt1 : _ < a := lt_of_le_of_ne (Scheme.le_iff_specializes.mpr hay) hne.symm
      have hlt2 : (((commonZero M t).comap
          (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
          (Stacks.Chow.integralComponentAt h).subschemeι) w <
          (((commonZero M t).comap
          (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
          (Stacks.Chow.integralComponentAt h).subschemeι) w' :=
        lt_of_le_of_ne (Scheme.le_iff_specializes.mpr h1) (Ne.symm heq)
      have hfin : Order.height ((((commonZero M t).comap
          (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
          (Stacks.Chow.integralComponentAt h).subschemeι) w') < ⊤ :=
        lt_of_le_of_lt (Order.height_mono hlt1.le) (by rw [ha]; simp)
      have h3 := Order.height_strictMono hlt1 hfin
      rw [ha] at h3
      have h4 : Order.height ((((commonZero M t).comap
          (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
          (Stacks.Chow.integralComponentAt h).subschemeι) w') = 0 := by
        have h5 : (Order.height ((((commonZero M t).comap
          (Stacks.Chow.integralComponentAt h).subschemeι).subschemeι ≫
          (Stacks.Chow.integralComponentAt h).subschemeι) w')) < 1 := h3
        exact ENat.lt_one_iff_eq_zero.mp h5
      exact (Order.height_eq_zero.mp h4).not_lt hlt2
  exact topologicalKrullDim_le_zero_of_specializes key

end KLOS.CoreProof

end
