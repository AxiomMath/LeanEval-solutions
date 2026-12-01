module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Geom1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue
public import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ImmediateSpecialization
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

set_option maxSynthPendingDepth 3

/-!
# N2: Krull's Hauptidealsatz at a prime divisor of a normal variety
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2

namespace KrullDivisor

/-- Algebraic core: in a Noetherian local ring, a prime `p₀` and an element `a` of the maximal
ideal outside `p₀`, there is a prime `Q ⊋ p₀` containing `a` with nothing strictly between. -/
lemma exists_prime_cover {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (p₀ : Ideal A) [p₀.IsPrime] (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A) (hap : a ∉ p₀) :
    ∃ Q : Ideal A, Q.IsPrime ∧ p₀ < Q ∧ a ∈ Q ∧
      ∀ P : Ideal A, P.IsPrime → p₀ ≤ P → P ≤ Q → P = p₀ ∨ P = Q := by
  have hne : (p₀ ⊔ Ideal.span {a}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top ?_
    exact sup_le (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top')) (by simpa using ha)
  obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes hne
  haveI : Q.IsPrime := hQ.isPrime
  have haQ : a ∈ Q := hQ.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
  have hp₀Q : p₀ ≤ Q := le_trans le_sup_left hQ.1.2
  have hlt : p₀ < Q := lt_of_le_of_ne hp₀Q (fun h => hap (h ▸ haQ))
  refine ⟨Q, inferInstance, hlt, haQ, ?_⟩
  intro P hP h1 h2
  by_contra hcon
  push Not at hcon
  have hP1 : p₀ < P := lt_of_le_of_ne h1 (Ne.symm hcon.1)
  have hP2 : P < Q := lt_of_le_of_ne h2 hcon.2
  have hh := Ideal.map_height_le_one_of_mem_minimalPrimes hQ
  let f := Ideal.Quotient.mk p₀
  have hfP : P.map f ≠ ⊥ := by
    intro h
    have : P ≤ p₀ := by
      have := Ideal.comap_mono (f := f) h.le
      rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr h1] at this
    exact absurd hP1 (not_lt_of_ge this)
  haveI : (P.map f).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact h1)
  haveI : (Q.map f).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hp₀Q)
  have hlt' : P.map f < Q.map f := by
    refine lt_of_le_of_ne (Ideal.map_mono hP2.le) ?_
    intro h
    have := congrArg (Ideal.comap f) h
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr h1, sup_eq_left.mpr hp₀Q] at this
    exact hP2.ne this
  haveI : (Q.map f).FiniteHeight := ⟨Or.inr (ne_top_of_le_ne_top (by simp) hh |> fun _ => by
    exact (lt_of_le_of_lt hh (by norm_num)).ne)⟩
  have h0 : (P.map f).height ≠ 0 := fun h => hfP (Ideal.height_eq_zero_iff_eq_bot.mp h)
  have h1' := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt'
  have h2' : 0 < (P.map f).height := pos_iff_ne_zero.mpr h0
  have : (2 : ℕ∞) ≤ (Q.map f).height := by
    have : (P.map f).height + 1 ≤ (Q.map f).height := Order.add_one_le_of_lt h1'
    have h1le : (1 : ℕ∞) ≤ (P.map f).height := Order.one_le_iff_pos.mpr h2'
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ := le_trans (add_le_add_left h1le 1 |>.trans' le_rfl |> fun h => by simpa [add_comm] using h) this
  have := le_trans this hh
  norm_num at this

/-- Geometric core. -/
lemma exists_immediate {X S : Scheme.{u}} [IsLocallyNoetherian S] (χ : S ⟶ X) {t₀ v : S}
    (htv : t₀ ⤳ v) [IsDomain (X.presheaf.stalk (χ v))] (hdvr : IsDiscreteValuationRing (X.presheaf.stalk (χ v)))
    (hne : χ t₀ ≠ χ v) :
    ∃ w : S, TopologicalSpace.IsImmediateSpecialization t₀ w ∧ w ⤳ v ∧ χ w = χ v := by
  obtain ⟨p₀, hp₀⟩ : t₀ ∈ Set.range (S.fromSpecStalk v) := by
    rw [Scheme.range_fromSpecStalk]; exact htv
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (χ v))
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hcomp : ∀ P : ↥(Spec (S.presheaf.stalk v)),
      χ (S.fromSpecStalk v P) =
        X.fromSpecStalk (χ v) (PrimeSpectrum.comap (χ.stalkMap v).hom P) := by
    intro P
    have := Scheme.SpecMap_stalkMap_fromSpecStalk (f := χ) (x := v)
    have h2 : (Spec.map (χ.stalkMap v) ≫ X.fromSpecStalk (χ v)) P =
        (S.fromSpecStalk v ≫ χ) P := by rw [this]
    exact h2.symm
  have key : ∀ P : ↥(Spec (S.presheaf.stalk v)), (χ.stalkMap v).hom ϖ ∈ P.asIdeal →
      χ (S.fromSpecStalk v P) = χ v := by
    intro P hP
    rw [hcomp]
    have h1 : PrimeSpectrum.comap (χ.stalkMap v).hom P = IsLocalRing.closedPoint (X.presheaf.stalk (χ v)) := by
      apply PrimeSpectrum.ext
      apply le_antisymm
      · exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top')
      · show IsLocalRing.maximalIdeal _ ≤ _
        rw [hm, Ideal.span_singleton_le_iff_mem]
        exact hP
    rw [h1, Scheme.fromSpecStalk_closedPoint]
  have hemb := (S.fromSpecStalk v).isEmbedding
  have hspec : ∀ P P' : ↥(Spec (S.presheaf.stalk v)),
      S.fromSpecStalk v P ⤳ S.fromSpecStalk v P' ↔ P.asIdeal ≤ P'.asIdeal := fun P P' => by
    refine (hemb.isInducing.specializes_iff).trans ?_
    exact (PrimeSpectrum.le_iff_specializes P P').symm
  set a := (χ.stalkMap v).hom ϖ with ha_def
  have ha : a ∈ IsLocalRing.maximalIdeal (S.presheaf.stalk v) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hϖ.not_isUnit (isUnit_of_map_unit (χ.stalkMap v).hom ϖ hu)
  have hap : a ∉ p₀.asIdeal := fun h => hne (by rw [← hp₀, key p₀ h])
  obtain ⟨Q, hQ, hlt, haQ, hcov⟩ := exists_prime_cover p₀.asIdeal a ha hap
  let Qp : ↥(Spec (S.presheaf.stalk v)) := ⟨Q, hQ⟩
  have hwv : S.fromSpecStalk v Qp ⤳ v := by
    have := (hspec Qp (IsLocalRing.closedPoint _)).2 (IsLocalRing.le_maximalIdeal hQ.ne_top)
    rwa [Scheme.fromSpecStalk_closedPoint] at this
  refine ⟨S.fromSpecStalk v Qp, ⟨?_, ?_, ?_⟩, hwv, key Qp haQ⟩
  · rw [← hp₀, hspec]; exact hlt.le
  · rw [← hp₀]
    intro h
    have := hemb.injective h
    exact hlt.ne (by exact congrArg PrimeSpectrum.asIdeal this)
  · intro z hz1 hz2
    obtain ⟨Pz, rfl⟩ : z ∈ Set.range (S.fromSpecStalk v) := by
      rw [Scheme.range_fromSpecStalk]; exact hz2.trans hwv
    rw [← hp₀, hspec] at hz1
    rw [hspec] at hz2
    rcases hcov Pz.asIdeal Pz.isPrime hz1 hz2 with h | h
    · left; rw [← hp₀]; congr 1; exact PrimeSpectrum.ext h
    · right; congr 1; exact PrimeSpectrum.ext h

end KrullDivisor

variable {k : Type u} [Field k]

/-- **Krull's Hauptidealsatz at a prime divisor of a normal variety.** -/
theorem krull_divisor_proof {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    {S : Scheme.{u}} (gS : S ⟶ Spec (.of k)) [LocallyOfFiniteType gS] [QuasiCompact gS]
    (χ : S ⟶ X) (hχ : χ ≫ f = gS) {T₀ : Set S} (hT₀ : IsIrreducible T₀) (hT₀c : IsClosed T₀)
    (hdense : closure (χ '' T₀) = Set.univ) {v : S} (hv : v ∈ T₀) (i : CodimOne X)
    (hvi : χ v = i.1) :
    ∃ T : Set S, IsIrreducible T ∧ IsClosed T ∧ v ∈ T ∧ T ⊆ T₀ ∩ χ ⁻¹' closure {i.1} ∧
      topologicalKrullDim T₀ ≤ topologicalKrullDim T + 1 := by
  haveI := hX.irreducible
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian gS
  obtain ⟨t₀, ht₀⟩ := QuasiSober.sober hT₀ hT₀c
  have hcl : closure {t₀} = T₀ := ht₀.def
  have htv : t₀ ⤳ v := specializes_iff_mem_closure.2 (hcl ▸ hv)
  have ht₀T : t₀ ∈ T₀ := hcl ▸ subset_closure rfl
  -- χ t₀ is the generic point of X
  have hgen : ∀ y : X, χ t₀ ⤳ y := by
    intro y
    rw [specializes_iff_mem_closure]
    have : y ∈ closure (χ '' T₀) := by rw [hdense]; trivial
    refine closure_minimal ?_ isClosed_closure this
    rintro _ ⟨s, hs, rfl⟩
    have : t₀ ⤳ s := specializes_iff_mem_closure.2 (hcl ▸ hs)
    exact specializes_iff_mem_closure.1 (this.map χ.continuous)
  have hne : χ t₀ ≠ χ v := by
    intro h
    have h0 : coheight (χ t₀) = 0 := Order.coheight_eq_zero.mpr fun y _ => hgen y
    have h1 : coheight (χ v) = 1 := by rw [hvi]; exact i.2
    rw [h, h1] at h0
    exact one_ne_zero h0
  haveI : IsDiscreteValuationRing (X.presheaf.stalk (χ v)) :=
    isDiscreteValuationRing_stalk_of_coheight_eq_one (X := X) (by rw [hvi]; exact i.2)
  obtain ⟨w, hw, hwv, hχw⟩ := KrullDivisor.exists_immediate χ htv this hne
  have hwT : w ∈ T₀ := hcl ▸ specializes_iff_mem_closure.1 hw.1
  refine ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure,
    specializes_iff_mem_closure.1 hwv, ?_, ?_⟩
  · refine Set.subset_inter (closure_minimal (Set.singleton_subset_iff.2 hwT) hT₀c) ?_
    refine closure_minimal (Set.singleton_subset_iff.2 ?_) (isClosed_closure.preimage χ.continuous)
    rw [Set.mem_preimage, hχw, hvi]
    exact subset_closure rfl
  · have h1 := dim_closure_singleton gS t₀
    have h2 := dim_closure_singleton gS w
    rw [hcl] at h1
    rw [h1, h2]
    have h3 := trdeg_residueField_eq_add_one_of_isImmediateSpecialization k S gS hw
    have h4 : trdegAt gS t₀ = trdegAt gS w + 1 := by
      unfold trdegAt
      rw [h3, map_add, map_one]
    rw [h4]
    exact le_of_eq (by push_cast; rfl)

end KLOS.Chow.N2

end
