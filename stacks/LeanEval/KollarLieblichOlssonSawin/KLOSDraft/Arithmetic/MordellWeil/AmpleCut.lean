module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.PencilProofs.Trivialize
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Base
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Step

set_option maxSynthPendingDepth 3

/-!
# Ample sections meet every closed set of large dimension

`ample_cut_nonempty`: `X` proper over a field, `Y ⊂ X` closed of dimension `≥ c` and `s_1, …, s_c`
sections of positive powers of an ample invertible sheaf.  Then `Y ∩ Z(s_1) ∩ ⋯ ∩ Z(s_c) ≠ ∅`.
Induction on `c`, using `KLOS.Bertini.Tuple.Proved.dim_inter_zeroLocus_ge`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS.MordellWeil.AmpleCut

theorem series_last_dim_ge {T : Type*} [TopologicalSpace T] (l : LTSeries (IrreducibleCloseds T)) :
    (l.length : WithBot ℕ∞) ≤ topologicalKrullDim ↥(l.last : Set T) := by
  set D := l.last with hD
  have hle : ∀ i, l i ≤ D := fun i => l.monotone (Fin.le_last i)
  let pre : ∀ C : IrreducibleCloseds T, C ≤ D → IrreducibleCloseds ↥(D : Set T) := fun C hC =>
    { carrier := (Subtype.val : ↥(D : Set T) → T) ⁻¹' C
      isIrreducible' := by
        have : IrreducibleSpace (C : Set T) := Subtype.irreducibleSpace C.isIrreducible
        have he : Set.inclusion (show (C : Set T) ⊆ D from hC) '' (Set.univ : Set (C : Set T)) =
            (Subtype.val : ↥(D : Set T) → T) ⁻¹' C := by
          ext x
          refine ⟨?_, fun hx => ⟨⟨x.1, hx⟩, Set.mem_univ _, rfl⟩⟩
          rintro ⟨y, -, rfl⟩
          exact y.2
        rw [← he]
        exact (IrreducibleSpace.isIrreducible_univ (C : Set T)).image _
          (continuous_inclusion hC).continuousOn
      isClosed' := C.isClosed.preimage continuous_subtype_val }
  have hmono : ∀ C C' (hC : C ≤ D) (hC' : C' ≤ D), C < C' → pre C hC < pre C' hC' := by
    intro C C' hC hC' hlt
    refine lt_of_le_of_ne (fun x hx => hlt.le hx) ?_
    intro heq
    have : (C : Set T) = C' := by
      apply Set.Subset.antisymm hlt.le
      intro x hx
      have hxD : x ∈ (D : Set T) := hC' hx
      have : (⟨x, hxD⟩ : ↥(D : Set T)) ∈ (pre C' hC' : Set ↥(D : Set T)) := hx
      rw [← heq] at this
      exact this
    exact hlt.ne (IrreducibleCloseds.ext this)
  let l' : LTSeries (IrreducibleCloseds ↥(D : Set T)) :=
    { length := l.length
      toFun := fun i => pre (l i) (hle i)
      step := fun i => hmono _ _ (hle _) (hle _) (l.step i) }
  exact Order.LTSeries.length_le_krullDim l'

/-- A closed subset of dimension `≥ c` contains an irreducible closed subset of dimension `≥ c`. -/
theorem exists_irred_dim_ge {T : Type*} [TopologicalSpace T] {Y : Set T} (hY : IsClosed Y) (c : ℕ)
    (h : (c : WithBot ℕ∞) ≤ topologicalKrullDim ↥Y) :
    ∃ D : IrreducibleCloseds T, (D : Set T) ⊆ Y ∧
      (c : WithBot ℕ∞) ≤ topologicalKrullDim ↥(D : Set T) := by
  have h' : (c : WithBot ℕ∞) ≤ Order.krullDim (IrreducibleCloseds ↥Y) := h
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.1 h'
  let g : IrreducibleCloseds ↥Y → IrreducibleCloseds T := fun C =>
    { carrier := Subtype.val '' (C : Set ↥Y)
      isIrreducible' := C.isIrreducible.image _ continuous_subtype_val.continuousOn
      isClosed' := hY.isClosedEmbedding_subtypeVal.isClosedMap _ C.isClosed }
  have hg : StrictMono g := by
    intro C C' hlt
    refine lt_of_le_of_ne (Set.image_mono hlt.le) ?_
    intro heq
    have : (C : Set ↥Y) = C' := Subtype.val_injective.image_injective (congrArg (fun z : IrreducibleCloseds T => (z : Set T)) heq)
    exact hlt.ne (IrreducibleCloseds.ext this)
  have key := series_last_dim_ge (l.map g hg)
  refine ⟨(l.map g hg).last, ?_, by simpa [hl] using key⟩
  show Subtype.val '' (l.last : Set ↥Y) ⊆ Y
  rintro _ ⟨x, -, rfl⟩
  exact x.2

variable {F : Type u} [Field F] {X : Scheme.{u}}

/-- One cutting step: an ample power section drops the dimension of an irreducible closed set by
at most one. -/
theorem step (f : X ⟶ Spec (.of F)) [IsProper f]
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) {m : ℕ} (hm : 0 < m) (s : Γ(KLOS.tpow X A m, ⊤))
    (D : IrreducibleCloseds X) (c : ℕ) (hD : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim ↥(D : Set X)) :
    (c : WithBot ℕ∞) ≤ topologicalKrullDim ↥((D : Set X) ∩ KLOS.zeroSetOf (KLOS.tpow X A m) s) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hne : topologicalKrullDim X ≠ ⊤ := topologicalKrullDim_ne_top_of_locallyOfFiniteType F f
  have hDne : topologicalKrullDim ↥(D : Set X) ≠ ⊤ :=
    ne_top_of_le_ne_top hne (topologicalKrullDim_subspace_le X D)
  have hDbot : topologicalKrullDim ↥(D : Set X) ≠ ⊥ := by
    intro hb; rw [hb] at hD; exact absurd hD (by simp)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim ↥(D : Set X) = (d : WithBot ℕ∞) := by
    generalize topologicalKrullDim ↥(D : Set X) = z at *
    induction z using WithBot.recBotCoe with
    | bot => exact absurd rfl hDbot
    | coe z =>
      induction z using ENat.recTopCoe with
      | top => exact absurd rfl hDne
      | coe n => exact ⟨n, rfl⟩
  have hcd : c + 1 ≤ d := by
    rw [hd] at hD; exact_mod_cast hD
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (KLOS.tpow X A m) :=
    KLOS.Lsim.isInvertible_tpow A m
  haveI : Stacks.Ample.IsInvertibleModule X (Stacks.Ample.tensorPowModule X A (m : ℤ)) :=
    inferInstance
  have hL' : Scheme.Modules.IsAmple X (Stacks.Ample.tensorPowModule X A (m : ℤ)) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).2
      (KLOS.Link.Lift.isAmple_tensorPowModule A
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X A).1 hA) hm)
  let e := KLOS.Gen.tpowIso A m
  set s' := e.hom.app ⊤ s
  let Dsh := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨D, D.isClosed⟩
  have hsupp : (Dsh.support : Set X) = D := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; simp
  have key := KLOS.Bertini.Tuple.Proved.dim_inter_zeroLocus_ge f hL' Dsh (by rw [hsupp]; exact D.isIrreducible)
    d (by omega) (by rw [hsupp]; exact hd) s'
  have hzero : KLOS.Bertini.zeroLocus (Stacks.Ample.tensorPowModule X A (m : ℤ)) s' =
      KLOS.zeroSetOf (KLOS.tpow X A m) s := by
    rw [KLOS.Bertini.Jouanolou.PencilProofs.zeroLocus_eq_compl]
    unfold KLOS.zeroSetOf
    rw [Stacks.Ample.nonvanishingLocus_congr e s]
  rw [hsupp, hzero] at key
  refine le_trans ?_ key
  exact_mod_cast Nat.le_sub_of_add_le hcd


theorem ciSet_succ {c : ℕ} (L : Fin (c + 1) → X.Modules) (s : ∀ i, Γ(L i, ⊤)) :
    KLOS.ciSet L s = KLOS.zeroSetOf (L 0) (s 0) ∩
      KLOS.ciSet (fun i : Fin c => L i.succ) (fun i => s i.succ) := by
  ext x
  simp only [KLOS.ciSet, Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ]

theorem nonempty_of_dim_ge_zero {T : Type*} [TopologicalSpace T] {Y : Set T}
    (h : (0 : WithBot ℕ∞) ≤ topologicalKrullDim ↥Y) : Y.Nonempty := by
  by_contra hY
  rw [Set.not_nonempty_iff_eq_empty] at hY
  subst hY
  have : IsEmpty (IrreducibleCloseds ↥(∅ : Set T)) := ⟨fun C => by
    obtain ⟨x, _⟩ := C.isIrreducible.nonempty
    exact x.2.elim⟩
  have h2 : topologicalKrullDim ↥(∅ : Set T) = ⊥ := Order.krullDim_eq_bot (α := IrreducibleCloseds ↥(∅ : Set T))
  rw [h2] at h
  exact absurd h (by simp)

theorem cut_nonempty (f : X ⟶ Spec (.of F)) [IsProper f]
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) :
    ∀ (c : ℕ) (m : Fin c → ℕ), (∀ i, 0 < m i) → ∀ (s : ∀ i, Γ(KLOS.tpow X A (m i), ⊤))
      (Y : Set X), IsClosed Y → (c : WithBot ℕ∞) ≤ topologicalKrullDim ↥Y →
      (Y ∩ KLOS.ciSet (fun i : Fin c => KLOS.tpow X A (m i)) s).Nonempty := by
  intro c
  induction c with
  | zero =>
    intro m hm s Y hY hd
    obtain ⟨y, hy⟩ := nonempty_of_dim_ge_zero (by simpa using hd)
    exact ⟨y, hy, by simp [KLOS.ciSet]⟩
  | succ c ih =>
    intro m hm s Y hY hd
    obtain ⟨D, hDY, hDd⟩ := exists_irred_dim_ge hY (c + 1) hd
    have hst := step f A hA (hm 0) (s 0) D c hDd
    have hcl : IsClosed ((D : Set X) ∩ KLOS.zeroSetOf (KLOS.tpow X A (m 0)) (s 0)) := by
      refine D.isClosed.inter ?_
      exact KLOS.Lsim.Avoid.isClosed_zeroSetOf _ _
    obtain ⟨x, hx1, hx2⟩ := ih (fun i => m i.succ) (fun i => hm _) (fun i => s i.succ) _ hcl hst
    refine ⟨x, hDY hx1.1, ?_⟩
    rw [ciSet_succ (fun i : Fin (c + 1) => KLOS.tpow X A (m i)) s]
    exact ⟨hx1.2, hx2⟩

/-- One cutting step, for an arbitrary ample invertible module. -/
theorem step' (f : X ⟶ Spec (.of F)) [IsProper f]
    (L' : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L']
    (hL' : Scheme.Modules.IsAmple X L') (s : Γ(L', ⊤))
    (D : IrreducibleCloseds X) (c : ℕ) (hD : ((c + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim ↥(D : Set X)) :
    (c : WithBot ℕ∞) ≤ topologicalKrullDim ↥((D : Set X) ∩ KLOS.zeroSetOf L' s) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hne : topologicalKrullDim X ≠ ⊤ := topologicalKrullDim_ne_top_of_locallyOfFiniteType F f
  have hDne : topologicalKrullDim ↥(D : Set X) ≠ ⊤ :=
    ne_top_of_le_ne_top hne (topologicalKrullDim_subspace_le X D)
  have hDbot : topologicalKrullDim ↥(D : Set X) ≠ ⊥ := by
    intro hb; rw [hb] at hD; exact absurd hD (by simp)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim ↥(D : Set X) = (d : WithBot ℕ∞) := by
    generalize topologicalKrullDim ↥(D : Set X) = z at *
    induction z using WithBot.recBotCoe with
    | bot => exact absurd rfl hDbot
    | coe z =>
      induction z using ENat.recTopCoe with
      | top => exact absurd rfl hDne
      | coe n => exact ⟨n, rfl⟩
  have hcd : c + 1 ≤ d := by
    rw [hd] at hD; exact_mod_cast hD
  haveI : Stacks.Ample.IsInvertibleModule X L' := inferInstance
  let Dsh := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨D, D.isClosed⟩
  have hsupp : (Dsh.support : Set X) = D := by
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]; simp
  have key := KLOS.Bertini.Tuple.Proved.dim_inter_zeroLocus_ge f hL' Dsh
    (by rw [hsupp]; exact D.isIrreducible) d (by omega) (by rw [hsupp]; exact hd) s
  rw [hsupp, KLOS.Gen.zeroLocus_eq_zeroSetOf'] at key
  refine le_trans ?_ key
  exact_mod_cast Nat.le_sub_of_add_le hcd

theorem cut_nonempty' (f : X ⟶ Spec (.of F)) [IsProper f] :
    ∀ (c : ℕ) (L : Fin c → X.Modules)
      [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)],
      (∀ i, Scheme.Modules.IsAmple X (L i)) → ∀ (s : ∀ i, Γ(L i, ⊤))
      (Y : Set X), IsClosed Y → (c : WithBot ℕ∞) ≤ topologicalKrullDim ↥Y →
      (Y ∩ KLOS.ciSet L s).Nonempty := by
  intro c
  induction c with
  | zero =>
    intro L _ hL s Y hY hd
    obtain ⟨y, hy⟩ := nonempty_of_dim_ge_zero (by simpa using hd)
    exact ⟨y, hy, by simp [KLOS.ciSet]⟩
  | succ c ih =>
    intro L _ hL s Y hY hd
    obtain ⟨D, hDY, hDd⟩ := exists_irred_dim_ge hY (c + 1) hd
    have hst := step' f (L 0) (hL 0) (s 0) D c hDd
    have hcl : IsClosed ((D : Set X) ∩ KLOS.zeroSetOf (L 0) (s 0)) :=
      D.isClosed.inter (KLOS.Lsim.Avoid.isClosed_zeroSetOf _ _)
    obtain ⟨x, hx1, hx2⟩ := ih (fun i => L i.succ) (fun i => hL _) (fun i => s i.succ) _ hcl hst
    refine ⟨x, hDY hx1.1, ?_⟩
    rw [ciSet_succ L s]
    exact ⟨hx1.2, hx2⟩

end KLOS.MordellWeil.AmpleCut

end
