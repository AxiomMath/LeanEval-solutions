module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.BDaTop
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.BDaFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Locus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Top
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Geometry

set_option maxSynthPendingDepth 3

/-!
# Dimension drop for general tuples of members of a base point free linear system
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace Topology KLOS.Bertini Stacks.Ample

universe u

namespace KLOS.Ji.BDa

theorem subsingleton_of_irreducibleSpace_dim_le_zero {Y : Type*} [TopologicalSpace Y] [T0Space Y]
    [IrreducibleSpace Y] (hdim : topologicalKrullDim Y ≤ 0) : Subsingleton Y := by
  have key : ∀ x : Y, closure ({x} : Set Y) = Set.univ := by
    intro x
    have := eq_of_le_of_dim_le_zero hdim
      (a := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩)
      (b := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ Y, isClosed_univ⟩)
      (fun _ _ => Set.mem_univ _)
    exact congrArg (fun s : IrreducibleCloseds Y => (s : Set Y)) this
  refine ⟨fun x y => ?_⟩
  exact (inseparable_iff_closure_eq.2 ((key x).trans (key y).symm)).eq

theorem dim_inter_lt {Y : Type*} [TopologicalSpace Y] [T0Space Y] {T S : Set Y}
    (hTc : IsClosed T) (hT : IsIrreducible T) (hS : IsClosed S) (hne : ¬ T ⊆ S) {d : ℕ}
    (hd : topologicalKrullDim T = (d : WithBot ℕ∞)) :
    topologicalKrullDim (T ∩ S : Set Y) < (d : WithBot ℕ∞) := by
  rcases d with _ | d
  · haveI : IrreducibleSpace T := Subtype.irreducibleSpace hT
    haveI := subsingleton_of_irreducibleSpace_dim_le_zero (Y := T) (by rw [hd]; rfl)
    haveI : IsEmpty (T ∩ S : Set Y) := by
      refine ⟨fun ⟨x, hxT, hxS⟩ => hne fun y hy => ?_⟩
      have : (⟨y, hy⟩ : T) = ⟨x, hxT⟩ := Subsingleton.elim _ _
      have := congrArg Subtype.val this
      simp only at this
      rw [this]; exact hxS
    rw [KLOS.Bertini.topologicalKrullDim_empty]
    exact WithBot.bot_lt_coe _
  · have := KLOS.Bertini.Tuple.topologicalKrullDim_inter_le hTc hT hS hne (d := d + 1) (by omega) hd
    exact (KLOS.Bertini.Tuple.Spread.le_iff_lt_add_one (d := d)).1 (by simpa using this)


theorem iUnion_lt {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι] (A : ι → Set X)
    (hA : ∀ i, IsClosed (A i)) (B : ℕ)
    (hb : ∀ i, topologicalKrullDim (A i) < (B : WithBot ℕ∞)) :
    topologicalKrullDim (⋃ i, A i : Set X) < (B : WithBot ℕ∞) := by
  rcases B with _ | B
  · have h0 : ∀ i, topologicalKrullDim (A i) ≤ ⊥ := fun i => by
      have := hb i
      induction h : topologicalKrullDim (A i) using WithBot.recBotCoe with
      | bot => exact le_rfl
      | coe x =>
        rw [h] at this
        exact absurd (WithBot.coe_lt_coe.1 (by exact_mod_cast this)) (by simp)
    have := KLOS.Bertini.topologicalKrullDim_iUnion_le A hA ⊥ h0
    exact lt_of_le_of_lt this (WithBot.bot_lt_coe _)
  · have h0 : ∀ i, topologicalKrullDim (A i) ≤ (B : WithBot ℕ∞) := fun i =>
      (KLOS.Bertini.Tuple.Spread.le_iff_lt_add_one (d := B)).2 (hb i)
    have := KLOS.Bertini.topologicalKrullDim_iUnion_le A hA _ h0
    exact (KLOS.Bertini.Tuple.Spread.le_iff_lt_add_one (d := B)).1 this


section

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {L : X.Modules}
  [IsInvertibleModule X L] {V : KLOS.Bertini.LinSys f L} [FiniteDimensional k V]

/-- **One-step dimension drop.**  For a base point free system `V` and a closed `Z` of dimension
`< b`, a general member `y` has `dim (Z ∩ Z(y)) < b - 1`. -/
theorem general_dim_lt_pred [NoetherianSpace X] (hbf : ∀ x : X, ∃ w : V, x ∉ locus w)
    {Z : Set X} (hZ : IsClosed Z) {b : ℕ} (hb : topologicalKrullDim Z < (b : WithBot ℕ∞)) :
    IsGeneral (k := k) (V := V)
      (fun y => topologicalKrullDim (Z ∩ locus y : Set X) < ((b - 1 : ℕ) : WithBot ℕ∞)) := by
  haveI : Finite (Top.Comps Z) := (Top.Comps.finite hZ).to_subtype
  let g : Top.Comps Z → X := fun T => (Top.Comps.irreducible T.2).genericPoint
  have hg : ∀ T : Top.Comps Z, closure ({g T} : Set X) = T := fun T => by
    have := (Top.Comps.irreducible T.2).isGenericPoint_genericPoint_closure
    rw [(Top.Comps.isClosed hZ T.2).closure_eq] at this
    exact this
  have hgmem : ∀ T : Top.Comps Z, g T ∈ (T : Set X) := fun T => by
    rw [← hg T]; exact subset_closure rfl
  have hgen : IsGeneral (k := k) (V := V) (fun y => ∀ T : Top.Comps Z, g T ∉ locus y) := by
    refine IsGeneral.forall_finite fun T => ?_
    have hK : KLOS.Ji.vanishingAt V (g T) ≠ ⊤ := by
      obtain ⟨w, hw⟩ := hbf (g T)
      intro htop
      exact hw (by
        have : w ∈ KLOS.Ji.vanishingAt V (g T) := by rw [htop]; trivial
        exact this)
    exact (KLOS.Bertini.S16.isGeneral_notMem_of_ne_top _ hK).mono fun y hy => hy
  refine hgen.mono fun y hy => ?_
  have hly : IsClosed (locus y) := KLOS.Bertini.Jouanolou.isClosed_zeroLocus _
  have hcov : (Z ∩ locus y : Set X) = ⋃ T : Top.Comps Z, ((T : Set X) ∩ locus y) := by
    ext x
    constructor
    · rintro ⟨hxZ, hxy⟩
      obtain ⟨C, hC, hxC⟩ := Top.exists_comp_superset hZ (S := {x}) (by simpa using hxZ)
        isIrreducible_singleton
      exact Set.mem_iUnion.2 ⟨⟨C, hC⟩, hxC (by simp), hxy⟩
    · intro hx
      obtain ⟨T, hxT, hxy⟩ := Set.mem_iUnion.1 hx
      exact ⟨Top.Comps.subset T.2 hxT, hxy⟩
  rw [hcov]
  refine iUnion_lt _ (fun T => (Top.Comps.isClosed hZ T.2).inter hly) _ fun T => ?_
  have hTirr := Top.Comps.irreducible T.2
  haveI : Nonempty (T : Set X) := hTirr.nonempty.to_subtype
  have hle : topologicalKrullDim (T : Set X) < (b : WithBot ℕ∞) :=
    lt_of_le_of_lt (KLOS.Bertini.topologicalKrullDim_mono (Top.Comps.subset T.2)) hb
  obtain ⟨d, hd, hdb⟩ := exists_nat_of_lt topologicalKrullDim_ne_bot hle
  have hnot : ¬ (T : Set X) ⊆ locus y := fun hsub => hy T (hsub (hgmem T))
  have := dim_inter_lt (Top.Comps.isClosed hZ T.2) hTirr hly hnot hd
  refine lt_of_lt_of_le this ?_
  exact_mod_cast (by omega : d ≤ b - 1)

theorem isClosed_iInter_locus {c : ℕ} (τ : Fin c → V) : IsClosed (⋂ i, locus (τ i) : Set X) :=
  isClosed_iInter fun i => KLOS.Bertini.Jouanolou.isClosed_zeroLocus _

theorem cons_inter_eq (Z : Set X) {c : ℕ} (t : Fin c → V) (y : V) :
    ((⋂ i, zeroLocus L (sec ((Fin.cons y t : Fin (c + 1) → V) i))) ∩ Z : Set X) =
      (Z ∩ ⋂ i, locus (t i) : Set X) ∩ locus y := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  change (x ∈ locus y ∧ ∀ i, x ∈ locus (t i)) ∧ x ∈ Z ↔ (x ∈ Z ∧ ∀ i, x ∈ locus (t i)) ∧ x ∈ locus y
  tauto

/-- **General tuples cut dimension down** (spreading out + Fubini). -/
theorem general_tuple_dim_lt [Infinite k] [IsProper f] [NoetherianSpace X]
    (hbf : ∀ x : X, ∃ w : V, x ∉ locus w) {Z : Set X} (hZ : IsClosed Z) {e : ℕ}
    (hZe : topologicalKrullDim Z ≤ (e : WithBot ℕ∞)) (c : ℕ) :
    IsGeneral (k := k) (V := Fin c → V)
      (fun τ => topologicalKrullDim (Z ∩ ⋂ i, locus (τ i) : Set X) <
        ((e + 1 - c : ℕ) : WithBot ℕ∞)) := by
  induction c with
  | zero =>
    refine isGeneral_true _ fun τ => ?_
    have : (Z ∩ ⋂ i : Fin 0, locus (τ i) : Set X) = Z := by simp
    rw [this]
    exact (KLOS.Bertini.Tuple.Spread.le_iff_lt_add_one (d := e)).1 hZe
  | succ c ih =>
    set D := Scheme.IdealSheafData.vanishingIdeal (⟨Z, hZ⟩ : TopologicalSpace.Closeds X) with hDdef
    have hD : (D.support : Set X) = Z := Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨Z, hZ⟩
    have key := Fam.isGeneral_tuple_dim_lt_of_dense f L V (c + 1) D (e + 1 - (c + 1)) (by
      intro φ hφ hne
      obtain ⟨t, y, hφ', hQ₁, hQ⟩ := KLOS.Bertini.Tuple.exists_good_cons (k := k)
        (fun t : Fin c → V => topologicalKrullDim (Z ∩ ⋂ i, locus (t i) : Set X) <
          ((e + 1 - c : ℕ) : WithBot ℕ∞)) ih
        (fun t y => topologicalKrullDim ((Z ∩ ⋂ i, locus (t i) : Set X) ∩ locus y : Set X) <
          ((e + 1 - (c + 1) : ℕ) : WithBot ℕ∞))
        (fun t ht => by
          have := general_dim_lt_pred hbf (hZ.inter (isClosed_iInter_locus t)) ht
          refine this.mono fun y hy => ?_
          have e1 : e + 1 - c - 1 = e + 1 - (c + 1) := by omega
          rwa [e1] at hy)
        hφ hne
      refine ⟨Fin.cons y t, hφ', ?_⟩
      rw [hD, cons_inter_eq]
      exact hQ)
    refine key.mono fun s hs => ?_
    rw [hD] at hs
    have e2 : (Z ∩ ⋂ i, locus (s i) : Set X) = (⋂ i, zeroLocus L (sec (s i))) ∩ Z :=
      Set.inter_comm _ _
    rw [e2]
    exact hs

theorem dim_add_le_of_lt {a : WithBot ℕ∞} {e c : ℕ} (h : a < ((e + 1 - c : ℕ) : WithBot ℕ∞)) :
    a + (c : WithBot ℕ∞) ≤ (e : WithBot ℕ∞) := by
  by_cases hc : c ≤ e
  · have h1 : a ≤ ((e - c : ℕ) : WithBot ℕ∞) := by
      have : e + 1 - c = (e - c) + 1 := by omega
      rw [this] at h
      exact (KLOS.Bertini.Tuple.Spread.le_iff_lt_add_one (d := e - c)).2 h
    calc a + (c : WithBot ℕ∞) ≤ ((e - c : ℕ) : WithBot ℕ∞) + (c : WithBot ℕ∞) := by gcongr
      _ = (e : WithBot ℕ∞) := by exact_mod_cast Nat.sub_add_cancel hc
  · have : e + 1 - c = 0 := by omega
    rw [this] at h
    have hbot : a = ⊥ := by
      induction a using WithBot.recBotCoe with
      | bot => rfl
      | coe x => exact absurd (WithBot.coe_lt_coe.1 (by exact_mod_cast h)) (by simp)
    rw [hbot]; simp


end

end KLOS.Ji.BDa

end
