module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Curves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.GoodTuple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.FibreSection

set_option maxSynthPendingDepth 3

/-!
# Bertini curves: the good tuple and the leaves `exists_curve`, `exists_curve_pencil`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

theorem dim_codimTwo_lt (hX : NPVar X k f) {d : ℕ} (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) {B : Set X} (hBc : IsClosed B)
    (hB : ∀ b ∈ B, 2 ≤ coheight b) : topologicalKrullDim B < (d : WithBot ℕ∞) := by
  haveI : IrreducibleSpace X := hX.irreducible
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  have hle : topologicalKrullDim B ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
    refine topologicalKrullDim_le_of_forall_closure hBc fun x hx => ?_
    rw [topologicalKrullDim_closure_singleton_eq_height]
    have h := KLOS.height_add_coheight_eq (f := f) x
    rw [hdX] at h
    have h2 : (2 : ℕ∞) ≤ coheight x := hB x hx
    have h3 : ((d + 1 : ℕ) : ℕ∞) = height x + coheight x := by
      have := WithBot.coe_injective (h.trans (WithBot.coe_add _ _).symm)
      exact_mod_cast this
    have hfin : height x ≠ ⊤ := by
      intro ht
      rw [ht, top_add] at h3
      exact ENat.coe_ne_top _ h3
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hfin
    have hco : coheight x ≠ ⊤ := by
      intro ht
      rw [ht, add_top] at h3
      exact ENat.coe_ne_top _ h3
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hco
    rw [← ha, ← hb] at h3
    rw [← hb] at h2
    have h3' : d + 1 = a + b := by exact_mod_cast h3
    have h2' : 2 ≤ b := by exact_mod_cast h2
    rw [← ha]
    have : a ≤ d - 1 := by omega
    simpa using this
  exact lt_of_le_of_lt hle (by exact_mod_cast (by omega : d - 1 < d))

/-- A closed point of `tSupp D` outside `B`. -/
theorem exists_closedPt_outside (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {B : Set X} (hBc : IsClosed B) (hB : ∀ b ∈ B, 2 ≤ coheight b)
    (D : Set (CodimOne X)) (hD : D.Nonempty) :
    ∃ p : X, IsClosed ({p} : Set X) ∧ p ∈ tSupp D ∧ p ∉ B := by
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨y, hy⟩ := hD
  have hyB : y.1 ∉ B := fun h => by
    have := hB y.1 h
    rw [y.2] at this
    exact absurd this (by decide)
  have hne : (closure {y.1} ∩ Bᶜ : Set X).Nonempty := ⟨y.1, subset_closure rfl, hyB⟩
  obtain ⟨p, hp, hpc⟩ := nonempty_inter_closedPoints hne
    (isClosed_closure.isLocallyClosed.inter hBc.isOpen_compl.isLocallyClosed)
  refine ⟨p, mem_closedPoints_iff.1 hpc, Set.mem_iUnion₂.2 ⟨y, hy, hp.1⟩, hp.2⟩

open Stacks.SheafOfModules.Invertible (tensorPower) in
/-- **Good tuples (Bertini, book 10.1.3 / 10.1.15; Jouanolou).**  For an ample `A` on a normal
projective variety of dimension `d + 1 ≥ 2`, a closed `B` of codimension `≥ 2` and (optionally) a
t-pencil `𝒟` with base locus `B`, there are `m ≥ 1`, `L ≅ A^{⊗m}` and sections `s_0, …, s_{d-1}` of
`L` whose partial zero loci `T_j = ⋂_{i<j} Z(s_i)` have dimension `≤ d + 1 - j` and such that
`T_d = closure {c}` is an irreducible curve missing `B` and lying in no member of `𝒟`.
Proof: general `s ∈ V_m(P)^d` for `P = {p, q}` two closed points in different members, using
`bertini_tuple_irreducible` (via `exists_stacks_tuple`) and a dense-genericity argument for `B`. -/
theorem exists_good_tuple (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = ((d + 1 : ℕ) : WithBot ℕ∞)) (A : Inv X)
    (hA : Scheme.Modules.IsAmple X A.1) (B : Set X) (hB : IsCodimTwo B)
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsTPencilWith 𝒟 B ∨ 𝒟 = ∅) :
    ∃ (m : ℕ) (L : Inv X), 1 ≤ m ∧
      Nonempty (L.1 ≅ tensorPower X.presheaf X.ringCatSheaf.2 A.1 (m : ℤ)) ∧
      ∃ (s : Fin d → Γ(L.1, ⊤)) (c : X), height c = 1 ∧ Tj s d = closure {c} ∧
        (∀ j, j ≤ d → topologicalKrullDim (Tj s j) ≤ ((d + 1 - j : ℕ) : WithBot ℕ∞)) ∧
        Disjoint (closure {c}) B ∧ (∀ D ∈ 𝒟, c ∉ tSupp D) := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : CharZero k := hX.charZero
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  obtain ⟨hBc, hBcoh⟩ := hB
  obtain ⟨P, hPf, hPc, hPB, hPD⟩ : ∃ P : Set X, P.Finite ∧ (∀ x ∈ P, IsClosed {x}) ∧
      Disjoint P B ∧ ∀ D ∈ 𝒟, ¬ P ⊆ tSupp D := by
    rcases h𝒟 with hB' | rfl
    · obtain ⟨D0, hD0, D1, hD1, hne⟩ := (KLOS.P648.Step.tPencil_infinite f 𝒟 B hB').nontrivial
      obtain ⟨p, hpc, hp, hpB⟩ := exists_closedPt_outside f hBc hBcoh D0 (hB'.finite_nonempty D0 hD0).2
      obtain ⟨q, hqc, hq, hqB⟩ := exists_closedPt_outside f hBc hBcoh D1 (hB'.finite_nonempty D1 hD1).2
      refine ⟨{p, q}, by simp, ?_, ?_, ?_⟩
      · intro x hx
        rcases hx with rfl | rfl
        · exact hpc
        · exact hqc
      · rw [Set.disjoint_left]
        intro x hx
        rcases hx with rfl | rfl
        · exact hpB
        · exact hqB
      · intro D hD hsub
        by_cases hDD : D = D0
        · subst hDD
          exact hqB (hB'.inter_subset D hD D1 hD1 hne ⟨hsub (by simp), hq⟩)
        · exact hpB (hB'.inter_subset D hD D0 hD0 hDD ⟨hsub (by simp), hp⟩)
    · exact ⟨∅, Set.finite_empty, by simp, Set.empty_disjoint _, by simp⟩
  have hBd := dim_codimTwo_lt f hX hd1 hdX hBc hBcoh
  obtain ⟨m, hm1, t, hT, hTB, hPT⟩ := GoodTuple.exists_stacks_tuple (f := f) (L := A.1) hX hdX hA
    P hPf hPc B hBc hPB hBd
  have hT0 := hT d le_rfl
  have hTd : (⋂ (i : Fin d) (_ : i.val < d), KLOS.Bertini.zeroLocus
      (Stacks.Ample.tensorPowModule X A.1 m) (KLOS.Bertini.sec (t i))) =
      ⋂ i, KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X A.1 m) (KLOS.Bertini.sec (t i)) := by
    ext x; simp only [Set.mem_iInter]
    exact ⟨fun h i => h i i.2, fun h i _ => h i⟩
  have hTcl : IsClosed (⋂ i, KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X A.1 m)
      (KLOS.Bertini.sec (t i))) :=
    isClosed_iInter fun i =>
      (Stacks.Chow.zeroSchemeOfSection X (Stacks.Ample.tensorPowModule X A.1 m)
        (KLOS.Bertini.sec (t i))).support.isClosed
  rw [hTd] at hT0
  obtain ⟨c, hc⟩ := QuasiSober.sober hT0.1.closure isClosed_closure
  have hcl : closure ({c} : Set X) = ⋂ i, KLOS.Bertini.zeroLocus
      (Stacks.Ample.tensorPowModule X A.1 m) (KLOS.Bertini.sec (t i)) := by
    rw [hc.def, hTcl.closure_eq]
  refine ⟨m, ⟨Stacks.Ample.tensorPowModule X A.1 m, inferInstance⟩, hm1,
    ⟨(Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X A.1 (m : ℤ)).symm⟩,
    fun i => KLOS.Bertini.sec (t i), c, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := topologicalKrullDim_closure_singleton_eq_height c
    rw [hcl, hT0.2] at h1
    have : ((d + 1 - d : ℕ) : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) := by
      rw [show d + 1 - d = 1 by omega]; rfl
    rw [this] at h1
    exact (WithBot.coe_injective h1).symm
  · exact (show Tj (fun i => KLOS.Bertini.sec (t i)) d = _ from hTd).trans hcl.symm
  · intro j hj
    exact le_of_eq (hT j hj).2
  · rw [hcl, Set.disjoint_iff_inter_eq_empty]
    exact hTB
  · intro D hD hcD
    rcases h𝒟 with hB' | rfl
    · apply hPD D hD
      have hDcl : IsClosed (tSupp D) := by
        unfold tSupp
        exact (hB'.finite_nonempty D hD).1.isClosed_biUnion fun y _ => isClosed_closure
      intro x hx
      have : x ∈ closure ({c} : Set X) := by rw [hcl]; exact hPT hx
      exact (closure_minimal (Set.singleton_subset_iff.2 hcD) hDcl) this
    · exact hD.elim

/-- Bertini curve (leaf `exists_curve` of the Hodge cluster). -/
theorem exists_curve' (d : ℕ) (hd1 : 1 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (hX : NPVar X k f) (A : Inv X) (hA : Scheme.Modules.IsAmple X A.1) (B : Set X)
    (hB : IsCodimTwo B) :
    ∃ c : X, height c = 1 ∧ Disjoint (closure {c}) B ∧ ∃ N μ : ℕ, 0 < N ∧ 0 < μ ∧
      ∀ M : Inv X, (μ : ℤ) * cdeg f M c = N * inum f (d + 1) hdX.le (fam A M (d + 1) d) := by
  obtain ⟨m, L, hm, hL, s, c, hc, hTd, hdim, hcB, -⟩ :=
    exists_good_tuple f hX d hd1 hdX A hA B hB ∅ (Or.inr rfl)
  obtain ⟨N, μ, hN, hμ, h⟩ := curve_of_good_tuple f hdX A hA m L hL hm s c hc hTd hdim
  exact ⟨c, hc, hcB, N, μ, hN, hμ, h⟩

/-- Bertini curve in no member of a pencil (leaf `exists_curve_pencil`). -/
theorem exists_curve_pencil' (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ))
    (hX : NPVar X k f) (A : Inv X) (hA : Scheme.Modules.IsAmple X A.1)
    (𝒟 : Set (Set (CodimOne X))) (B : Set X) (hB : IsTPencilWith 𝒟 B) :
    ∃ c : X, height c = 1 ∧ Disjoint (closure {c}) B ∧ (∀ D ∈ 𝒟, c ∉ tSupp D) ∧
      ∃ N μ : ℕ, 0 < N ∧ 0 < μ ∧
      ∀ M : Inv X, (μ : ℤ) * cdeg f M c = N * inum f (d + 1) hdX.le (fam A M (d + 1) d) := by
  obtain ⟨m, L, hm, hL, s, c, hc, hTd, hdim, hcB, hmem⟩ :=
    exists_good_tuple f hX d hd1 hdX A hA B hB.codimTwo 𝒟 (Or.inl hB)
  obtain ⟨N, μ, hN, hμ, h⟩ := curve_of_good_tuple f hdX A hA m L hL hm s c hc hTd hdim
  exact ⟨c, hc, hcB, hmem, N, μ, hN, hμ, h⟩

end KLOS.P648.Hodge

end
