module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.CartierRestriction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.CartierCut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.DegreeFacts.Height
public import StacksFrontier.AlgebraicGeometry.Chow.SectionZeroScheme.Stalk
public import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.StalkPrimes
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection

set_option maxSynthPendingDepth 3

/-!
# Height of the components of `Z ∩ V(σ)` (Krull's principal ideal theorem)

`interCompsI_height_of_principal`: if the stalks of an ideal sheaf `I` are principal, `z ∉ V(I)`,
and `w` is a generic point of a component of `closure z ∩ V(I)`, then
`dim closure z = dim closure w + 1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.CS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem dim_succ_of_principal [LocallyOfFiniteType f] (I : X.IdealSheafData) (z w : X)
    (hw : w ∈ CR.interCompsI I z) (hzI : z ∉ (I.support : Set X))
    (γ : X.presheaf.stalk w) (hγ : IdealSheafData.stalk I w = Ideal.span {γ}) :
    Stacks.Algebraization.dimClosureAt X w + 1 = Stacks.Algebraization.dimClosureAt X z := by
  classical
  have hwz : closure ({w} : Set X) ⊆ closure ({z} : Set X) ∩ (I.support : Set X) := hw.1.2
  have hwmem : w ∈ closure ({z} : Set X) ∩ (I.support : Set X) := hwz (subset_closure rfl)
  have hzw : z ⤳ w := specializes_iff_mem_closure.2 hwmem.1
  obtain ⟨p, hp⟩ := Stacks.Chow.exists_fromSpecStalk_eq hzw
  have hle := fun q => Stacks.Chow.le_iff_fromSpecStalk_mem_support I w q
  have hγp : γ ∉ p.asIdeal := by
    intro h
    apply hzI
    rw [← hp, ← hle p, hγ]
    exact (Ideal.span_singleton_le_iff_mem _).2 h
  have hγm : γ ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk w) := by
    have := (hle (IsLocalRing.closedPoint (X.presheaf.stalk w))).2
      (by rw [Scheme.fromSpecStalk_closedPoint]; exact hwmem.2)
    rw [hγ] at this
    exact (Ideal.span_singleton_le_iff_mem _).1 this
  have hdim : ringKrullDim (X.presheaf.stalk w ⧸ p.asIdeal) = 1 := by
    refine KLOS.Pdeg.ringKrullDim_quotient_eq_one p.asIdeal γ hγp hγm ?_
    intro Q hQ hQle
    let Q' : PrimeSpectrum (X.presheaf.stalk w) := ⟨Q, hQ⟩
    have hγQ : γ ∈ Q := hQle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self γ))
    have hpQ : p.asIdeal ≤ Q := le_trans le_sup_left hQle
    have hvI : X.fromSpecStalk w Q' ∈ (I.support : Set X) :=
      (hle Q').1 (by rw [hγ]; exact (Ideal.span_singleton_le_iff_mem _).2 hγQ)
    have h1 : z ⤳ X.fromSpecStalk w Q' := by
      rw [← hp]
      exact ((PrimeSpectrum.le_iff_specializes _ _).1 hpQ).map (X.fromSpecStalk w).continuous
    have h3 := Stacks.Chow.specializes_fromSpecStalk w Q'
    have hv1 : closure ({X.fromSpecStalk w Q'} : Set X) ⊆
        closure ({z} : Set X) ∩ (I.support : Set X) :=
      Set.subset_inter
        (closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 h1))
          isClosed_closure)
        ((I.support.2.closure_subset_iff).2 (Set.singleton_subset_iff.2 hvI))
    have hle' : closure ({w} : Set X) ≤ closure ({X.fromSpecStalk w Q'} : Set X) :=
      closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 h3))
        isClosed_closure
    have := hw.2 ⟨isIrreducible_singleton.closure, hv1⟩ hle'
    have hwv : w ⤳ X.fromSpecStalk w Q' :=
      specializes_iff_mem_closure.2 (this (subset_closure rfl))
    have h4 : X.fromSpecStalk w Q' = w := (h3.antisymm hwv).eq
    have h5 : X.fromSpecStalk w Q' = X.fromSpecStalk w (IsLocalRing.closedPoint (X.presheaf.stalk w)) := by
      rw [h4, Scheme.fromSpecStalk_closedPoint]
    have h6 := (X.fromSpecStalk w).isEmbedding.injective h5
    exact congrArg PrimeSpectrum.asIdeal h6
  have key := Stacks.Algebraization.ringKrullDim_quotient_add_dimClosureAt k f w p
  rw [hdim, hp] at key
  rw [← key, add_comm]

/-- Between `w` and a specialization `b` of height gap `≥ 2` there is an intermediate point
(dimension formula for varieties). -/
theorem exists_between [LocallyOfFiniteType f] (b w : X) (hwb : w ⤳ b)
    (hh : height b + 2 ≤ height w) (hw : height w ≠ ⊤) :
    ∃ w' : X, w ⤳ w' ∧ w' ⤳ b ∧ w' ≠ w ∧ w' ≠ b := by
  classical
  obtain ⟨P, hP⟩ := Stacks.Chow.exists_fromSpecStalk_eq hwb
  have key := Stacks.Algebraization.ringKrullDim_quotient_add_dimClosureAt k f b P
  unfold Stacks.Algebraization.dimClosureAt at key
  rw [KLOS.DegFacts.dim_closure_eq_height, KLOS.DegFacts.dim_closure_eq_height, hP] at key
  obtain ⟨nw, hnw⟩ := ENat.ne_top_iff_exists.1 hw
  obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top hw (le_trans le_self_add hh))
  rw [← hnw, ← hnb] at key hh
  have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk b ⧸ P.asIdeal) := by
    generalize ringKrullDim (X.presheaf.stalk b ⧸ P.asIdeal) = d at key ⊢
    induction d using WithBot.recBotCoe with
    | bot => simp at key
    | coe e =>
      have key' : e + (nb : ℕ∞) = (nw : ℕ∞) := by exact_mod_cast key
      have h6 : nb + 2 ≤ nw := by exact_mod_cast hh
      have : (2 : ℕ∞) ≤ e := by
        by_contra hlt
        push Not at hlt
        induction e using ENat.recTopCoe with
        | top => simp at hlt
        | coe e =>
          have : e < 2 := by exact_mod_cast hlt
          have : ((e : ℕ) : ℕ∞) + (nb : ℕ∞) = (nw : ℕ∞) := key'
          have : e + nb = nw := by exact_mod_cast this
          omega
      exact (WithBot.coe_le_coe.2 this : ((2 : ℕ∞) : WithBot ℕ∞) ≤ e)
  obtain ⟨l, hl⟩ := (Order.le_krullDim_iff (n := 2)).1 (by exact_mod_cast h2)
  let i1 : Fin (l.length + 1) := ⟨1, by omega⟩
  let i2 : Fin (l.length + 1) := ⟨2, by omega⟩
  have hs01 : l 0 < l i1 := l.strictMono (by simp [Fin.lt_def, i1])
  have hs12 : l i1 < l i2 := l.strictMono (by simp [Fin.lt_def, i1, i2])
  let c : PrimeSpectrum (X.presheaf.stalk b ⧸ P.asIdeal) → PrimeSpectrum (X.presheaf.stalk b) :=
    PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal)
  have hcinj : Function.Injective c :=
    PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk P.asIdeal) Ideal.Quotient.mk_surjective
  have hcmono : Monotone c := fun x y h => by
    show (c x).asIdeal ≤ (c y).asIdeal
    exact Ideal.comap_mono h
  have hPc : ∀ x, P.asIdeal ≤ (c x).asIdeal := fun x => by
    intro a ha
    show Ideal.Quotient.mk P.asIdeal a ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact x.asIdeal.zero_mem
  have hc01 : c (l 0) < c (l i1) := lt_of_le_of_ne (hcmono hs01.le) (fun h => hs01.ne (hcinj h))
  have hc12 : c (l i1) < c (l i2) := lt_of_le_of_ne (hcmono hs12.le) (fun h => hs12.ne (hcinj h))
  set Q := c (l i1)
  have hPQ : P ≠ Q := fun h => by
    have := hPc (l 0)
    have h2 : (c (l 0)).asIdeal < Q.asIdeal := hc01
    rw [← h] at h2
    exact lt_irrefl _ (lt_of_le_of_lt this h2)
  have hPQ' : P.asIdeal ≤ Q.asIdeal := hPc _
  have hQm : Q ≠ IsLocalRing.closedPoint (X.presheaf.stalk b) := fun h => by
    have : (c (l i2)).asIdeal ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk b) :=
      IsLocalRing.le_maximalIdeal (c (l i2)).2.ne_top
    have h2 : Q.asIdeal < (c (l i2)).asIdeal := hc12
    rw [h] at h2
    exact lt_irrefl _ (lt_of_le_of_lt this h2)
  refine ⟨X.fromSpecStalk b Q, ?_, Stacks.Chow.specializes_fromSpecStalk b Q, ?_, ?_⟩
  · rw [← hP]
    exact ((PrimeSpectrum.le_iff_specializes _ _).1 hPQ').map (X.fromSpecStalk b).continuous
  · intro h
    exact hPQ ((X.fromSpecStalk b).isEmbedding.injective (h.trans hP.symm)).symm
  · intro h
    apply hQm
    apply (X.fromSpecStalk b).isEmbedding.injective
    have : X.fromSpecStalk b (IsLocalRing.closedPoint (X.presheaf.stalk b)) = b :=
      Scheme.fromSpecStalk_closedPoint
    rw [h, this]

/-- Components of `Z ∩ V(σ)` have height `s` if `z ∉ V(σ)` has height `s + 1` (Krull). -/
theorem interCompsI_height [IsProper f] (I : X.IdealSheafData) (s : ℕ) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞)) (hzI : z ∉ (I.support : Set X))
    (hI : ∃ (N : InvMod X) (σ : Γ(N.M, ⊤)), I = Stacks.Chow.zeroSchemeOfSection X N.M σ) :
    ∀ w ∈ CR.interCompsI I z, height w = (s : ℕ∞) := by
  intro w hw
  obtain ⟨N, σ, rfl⟩ := hI
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} N.M 1 :=
    Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_one_of_isInvertible N.M inferInstance
  obtain ⟨g, hg⟩ := Stacks.Chow.SectionZeroScheme.exists_stalk_eq_span N.M 1 σ w
  rw [Set.range_unique] at hg
  have key := dim_succ_of_principal (f := f) _ z w hw hzI (g 0) hg
  unfold Stacks.Algebraization.dimClosureAt at key
  rw [KLOS.DegFacts.dim_closure_eq_height, KLOS.DegFacts.dim_closure_eq_height, hz] at key
  have key' : ((height w + 1 : ℕ∞) : WithBot ℕ∞) = (((s + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [← key]; rfl
  have := WithBot.coe_injective key'
  have h2 : height w + 1 = (s : ℕ∞) + 1 := by rw [this]; push_cast; rfl
  exact (ENat.add_left_injective_of_ne_top (by simp)) h2

end KLOS.Lift6410.CS

end
