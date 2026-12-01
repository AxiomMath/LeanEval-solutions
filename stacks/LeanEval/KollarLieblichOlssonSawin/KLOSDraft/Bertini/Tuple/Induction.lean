module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Fubini
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.CodimOne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.DimGe
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.MemZeroLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar
public import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

set_option maxSynthPendingDepth 3

/-!
# Induction on the number of sections (tuple Bertini)

From the external inputs of `Tuple/External.lean` we prove: for `m ≫ 0` and `c < n`, a general
tuple `(s₁,…,s_c) ∈ V_m(P)^c` has `⋂ Z(sᵢ)` geometrically irreducible of dimension `n - c`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.Tuple

open KLOS.Bertini.Tuple.Proved

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

theorem iInter_zeroLocus_eq_support {c : ℕ} (s : Fin c → Γ(L, ⊤)) :
    (⋂ i, zeroLocus L (s i) : Set X) = ((tupleIdeal L s).support : Set X) :=
  (support_tupleIdeal L s).symm

/-- The pointwise inductive step. -/
theorem step_pointwise [IsProper f] (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L)
    {c n : ℕ} (hcn : c + 2 ≤ n) (t : Fin c → V) (y : V)
    (hGood : GI f (tupleIdeal L (fun i => sec (t i))) ∧
      topologicalKrullDim (⋂ i, zeroLocus L (sec (t i)) : Set X) = ((n - c : ℕ) : WithBot ℕ∞))
    (hU : GI f (tupleIdeal L (fun i => sec (t i)) ⊔ zeroSchemeOfSection X L (sec y)) ∧
      ¬ ((tupleIdeal L (fun i => sec (t i))).support : Set X) ⊆ zeroLocus L (sec y)) :
    GI f (tupleIdeal L (fun i => sec ((Fin.cons y t : Fin (c + 1) → V) i))) ∧
      topologicalKrullDim (⋂ i, zeroLocus L (sec ((Fin.cons y t : Fin (c + 1) → V) i)) : Set X) =
        ((n - (c + 1) : ℕ) : WithBot ℕ∞) := by
  have e1 : (fun i => sec ((Fin.cons y t : Fin (c + 1) → V) i)) =
      (Fin.cons (sec y) (fun i => sec (t i)) : Fin (c + 1) → Γ(L, ⊤)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have hI : tupleIdeal L (fun i => sec ((Fin.cons y t : Fin (c + 1) → V) i)) =
      tupleIdeal L (fun i => sec (t i)) ⊔ zeroSchemeOfSection X L (sec y) := by
    rw [e1, tupleIdeal_cons]
  refine ⟨by rw [hI]; exact hU.1, ?_⟩
  rw [iInter_zeroLocus_eq_support, hI, Scheme.IdealSheafData.support_sup]
  rw [iInter_zeroLocus_eq_support] at hGood
  have hT := hGood.1.isIrreducible
  have hTc : IsClosed ((tupleIdeal L (fun i => sec (t i))).support : Set X) :=
    (tupleIdeal L (fun i => sec (t i))).support.isClosed
  have hS : IsClosed (zeroLocus L (sec y)) := (zeroSchemeOfSection X L (sec y)).support.isClosed
  have hd : topologicalKrullDim ((tupleIdeal L (fun i => sec (t i))).support : Set X) =
      ((n - c : ℕ) : WithBot ℕ∞) := hGood.2
  apply le_antisymm
  · have := topologicalKrullDim_inter_le hTc hT hS hU.2 (d := n - c) (by omega) hd
    exact this.trans_eq (by rw [show n - c - 1 = n - (c + 1) by omega])
  · have := dim_inter_zeroLocus_ge f hL (tupleIdeal L (fun i => sec (t i))) hT (n - c)
      (by omega) hd (sec y)
    exact (le_of_eq (by rw [show n - c - 1 = n - (c + 1) by omega])).trans this

/-- The lower bound for the dimension, valid for every last section. -/
theorem dim_cons_ge [IsProper f] (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L)
    {c n : ℕ} (hcn : c + 2 ≤ n) (t : Fin c → V) (y : V)
    (hGood : GI f (tupleIdeal L (fun i => sec (t i))) ∧
      topologicalKrullDim (⋂ i, zeroLocus L (sec (t i)) : Set X) = ((n - c : ℕ) : WithBot ℕ∞)) :
    ((n - (c + 1) : ℕ) : WithBot ℕ∞) ≤
      topologicalKrullDim (⋂ i, zeroLocus L (sec ((Fin.cons y t : Fin (c + 1) → V) i)) : Set X) := by
  have e1 : (fun i => sec ((Fin.cons y t : Fin (c + 1) → V) i)) =
      (Fin.cons (sec y) (fun i => sec (t i)) : Fin (c + 1) → Γ(L, ⊤)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [iInter_zeroLocus_eq_support, e1, tupleIdeal_cons, Scheme.IdealSheafData.support_sup]
  rw [iInter_zeroLocus_eq_support] at hGood
  have hd : topologicalKrullDim ((tupleIdeal L (fun i => sec (t i))).support : Set X) =
      ((n - c : ℕ) : WithBot ℕ∞) := hGood.2
  have := dim_inter_zeroLocus_ge f hL (tupleIdeal L (fun i => sec (t i))) hGood.1.isIrreducible
    (n - c) (by omega) hd (sec y)
  exact (le_of_eq (by rw [show n - c - 1 = n - (c + 1) by omega])).trans this

theorem exists_isGeneral_good [CharZero k] (hX : NPVar X k f) {n : ℕ}
    (hdim : topologicalKrullDim X = n) (hL : Scheme.Modules.IsAmple X L)
    (P : Set X) (hPf : P.Finite) (hPc : ∀ x ∈ P, IsClosed {x}) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ [FiniteDimensional k (VS f L P m)] (c : ℕ), c < n →
      IsGeneral (k := k) (V := Fin c → VS f L P m) (fun t =>
        GI f (tupleIdeal (tensorPowModule X L m) fun i => sec (t i)) ∧
        topologicalKrullDim (⋂ i, zeroLocus (tensorPowModule X L m) (sec (t i)) : Set X) =
          ((n - c : ℕ) : WithBot ℕ∞)) := by
  haveI : IsProper f := hX.isProper
  haveI : Infinite k := CharZero.infinite k
  haveI : GeometricallyIrreducible f := isGeometricallyIrreducible_of_npvar hX
  obtain ⟨m₁, hm₁⟩ := bertini_step_uniform f L hL P hPf hPc
  refine ⟨max m₁ 1, fun m hm _ => ?_⟩
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hm2 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hLm : Scheme.Modules.IsAmple X (tensorPowModule X L m) := by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = d := Int.eq_ofNat_of_zero_le (by omega)
    have h1 := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mp hL
    have h2 := Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple L d (by omega) h1
    exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).mpr h2
  intro c
  induction c with
  | zero =>
    intro _
    refine isGeneral_true _ (fun t => ⟨?_, ?_⟩)
    · rw [tupleIdeal_zero]; exact GI.bot
    · have : (⋂ i : Fin 0, zeroLocus (tensorPowModule X L m) (sec (t i)) : Set X) = Set.univ :=
        Set.iInter_of_empty _
      rw [this, Nat.sub_zero]
      exact (KLOS.topologicalKrullDim_eq_of_homeomorph (Homeomorph.Set.univ X)).trans hdim
  | succ c ih =>
    intro hc
    have ih := ih (by omega)
    have hU : ∀ t : Fin c → VS f L P m,
        (GI f (tupleIdeal (tensorPowModule X L m) fun i => sec (t i)) ∧
          topologicalKrullDim (⋂ i, zeroLocus (tensorPowModule X L m) (sec (t i)) : Set X) =
            ((n - c : ℕ) : WithBot ℕ∞)) →
        IsGeneral (k := k) (V := VS f L P m) (fun y =>
          GI f (tupleIdeal (tensorPowModule X L m) (fun i => sec (t i)) ⊔
            zeroSchemeOfSection X (tensorPowModule X L m) (sec y)) ∧
          ¬ ((tupleIdeal (tensorPowModule X L m) (fun i => sec (t i))).support : Set X) ⊆
            zeroLocus (tensorPowModule X L m) (sec y)) := by
      intro t ht
      refine hm₁ m hm1 _ ht.1 ?_ ?_
      · rw [← iInter_zeroLocus_eq_support, ht.2]
        exact_mod_cast (by omega : 2 ≤ n - c)
      · intro x hx
        rw [← iInter_zeroLocus_eq_support]
        exact Set.mem_iInter.mpr fun i => mem_zeroLocus_of_mem_VS f L P m (t i) x hx
    have hS := isGeneral_tuple_of_dense f (tensorPowModule X L m) (VS f L P m) (c + 1) (n - (c + 1))
      (fun φ hφ hne => by
        obtain ⟨t, y, hφ', hQ₁, hQ⟩ := exists_good_cons _ ih _ hU hφ hne
        have := step_pointwise hLm (VS f L P m) (by omega : c + 2 ≤ n) t y hQ₁ hQ
        exact ⟨_, hφ', this.1, le_of_eq this.2⟩)
    have hT := IsGeneral.comap_surj (tailLin (k := k) (VS f L P m) c)
      (tailLin_surjective _ c) ih
    refine (hS.and hT).mono fun s ⟨⟨hGI, hle⟩, hGood⟩ => ⟨hGI, ?_⟩
    have hs : s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
    refine le_antisymm hle ?_
    have := dim_cons_ge hLm (VS f L P m) (by omega : c + 2 ≤ n) (Fin.tail s) (s 0) hGood
    rw [← hs] at this
    exact this

end KLOS.Bertini.Tuple

end
