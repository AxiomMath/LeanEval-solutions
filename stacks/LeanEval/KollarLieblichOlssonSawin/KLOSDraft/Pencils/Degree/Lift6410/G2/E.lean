module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionLeaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.FibreCartier
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.StalkPrime

set_option maxSynthPendingDepth 3

/-!
# G2, task E: local algebra at a component `w` of `Z ∩ D`

Setting: `w ∈ closure {z} ∩ closure {y}`, maximal for this property (a component of `Z ∩ D`),
`a ∈ 𝒪_{X,w}` with divisor `[y]` near `w`.  Then `a𝒪_w` is the prime of `y`, `m_w` is the only prime
containing `J_w + (a)` (`J_w` the ideal of `Z`), and so on.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.G2

/-- (E3) A reduced quotient by an ideal whose radical is the maximal ideal is the residue field:
`length = 1`. -/
theorem length_eq_one_of_radical_eq_max {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    (hrad : I.radical = IsLocalRing.maximalIdeal R) (hred : IsReduced (R ⧸ I)) :
    Module.length R (R ⧸ I) = 1 := by
  have hI : I = IsLocalRing.maximalIdeal R := by
    apply le_antisymm (hrad ▸ Ideal.le_radical)
    intro x hx
    obtain ⟨n, hn⟩ : x ∈ I.radical := hrad ▸ hx
    have h0 : (Ideal.Quotient.mk I x) ^ n = 0 := by
      rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hn
    exact Ideal.Quotient.eq_zero_iff_mem.1 (hred.eq_zero _ ⟨n, h0⟩)
  subst hI
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
  exact Ideal.isMaximal_def.1 inferInstance

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

omit [IsIntegral X] [IsLocallyNoetherian X] in
/-- The ideal of `closure {z}` in `𝒪_{X,w}` is contained in a prime `P` iff the point of `P` lies in
`closure {z}`. -/
theorem stalk_le_iff_mem_closure (z w : X) (P : PrimeSpectrum (X.presheaf.stalk w)) :
    IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w ≤ P.asIdeal ↔
      X.fromSpecStalk w P ∈ closure ({z} : Set X) := by
  obtain ⟨W, hW, hwW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := w) trivial
  rw [IdealSheafData.stalk_eq_map_germ _ w ⟨W, hW⟩ hwW, Ideal.map_le_iff_le_comap]
  unfold Stacks.Chow.integralComponentAt
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  have hg : X.fromSpecStalk w P = hW.fromSpec (Spec.map (X.presheaf.germ W w hwW) P) := by
    rw [← hW.fromSpecStalk_eq_fromSpecStalk hwW]; rfl
  rw [hg]
  set q : PrimeSpectrum Γ(X, W) := Spec.map (X.presheaf.germ W w hwW) P with hq
  have : Ideal.comap (X.presheaf.germ W w hwW).hom P.asIdeal = q.asIdeal := rfl
  rw [this]
  have hc : IsClosed ((fun p : PrimeSpectrum Γ(X, W) => hW.fromSpec p) ⁻¹'
      (closure ({z} : Set X))) :=
    isClosed_closure.preimage hW.fromSpec.continuous
  have h2 : q ∈ PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal
      ((fun p : PrimeSpectrum Γ(X, W) => hW.fromSpec p) ⁻¹' (closure ({z} : Set X))) :
        Set Γ(X, W)) ↔
      q ∈ (fun p : PrimeSpectrum Γ(X, W) => hW.fromSpec p) ⁻¹' (closure ({z} : Set X)) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hc.closure_eq]
  rw [PrimeSpectrum.mem_zeroLocus] at h2
  exact h2

/-- (E1) Let `w` be a generic point of a component of `closure {z} ∩ closure {y}` (`y` a prime
divisor, `w ∈ closure {z}`), and `a ∈ 𝒪_{X,w}` with `div a = [y]` near `w`.  Then the only prime of
`𝒪_{X,w}` containing `J_w + (a)` is the maximal ideal.  (Primes of `𝒪_{X,w}` ↔ generizations of `w`;
a prime containing `a` contains a height-one prime containing `a` — Krull — i.e. a prime divisor
`y' ∋ w` with `ord_{y'} a > 0`, so `y' = y`; a prime containing `J_w` is a point of `closure {z}`;
maximality of `closure {w}` forces the prime to be `m_w`.) -/
theorem radical_stalk_sup_span_eq_max [IsNormal X] (z w : X) (hwz : w ∈ closure ({z} : Set X))
    (y : CodimOne X)
    (hmax : Maximal (fun S : Set X => IsIrreducible S ∧
      S ⊆ closure ({z} : Set X) ∩ closure ({y.1} : Set X)) (closure ({w} : Set X)))
    (a : X.presheaf.stalk w)
    (ha : ∀ y' : CodimOne X, w ∈ closure ({y'.1} : Set X) →
      X.ord (algebraMap (X.presheaf.stalk w) X.functionField a) y'.1 = if y' = y then 1 else 0) :
    (IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w ⊔ Ideal.span {a}).radical =
      IsLocalRing.maximalIdeal (X.presheaf.stalk w) := by
  have hJp : (IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w).IsPrime :=
    KLOS.Lift6410.SP.isPrime_stalk_integralComponentAt z w hwz
  have hwy : w ∈ closure ({y.1} : Set X) :=
    (hmax.prop.2 (subset_closure (Set.mem_singleton w))).2
  have hay := ha y hwy
  rw [if_pos rfl] at hay
  have ha0 : a ≠ 0 := by rintro rfl; simp at hay
  have ham : a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk w) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := (KLOS.isUnitAt_algebraMap_iff (X := X) ha0).2 hu
    have h2 : KLOS.IsUnitAt y.1 (algebraMap (X.presheaf.stalk w) X.functionField a) :=
      ⟨KLOS.loc_mono hwy h1.1, KLOS.loc_mono hwy h1.2⟩
    rw [KLOS.ord_eq_zero_of_isUnitAt h2] at hay
    exact zero_ne_one hay
  have hclosed : (X.fromSpecStalk w) (IsLocalRing.closedPoint (X.presheaf.stalk w)) = w :=
    Scheme.fromSpecStalk_closedPoint
  have hinj : Function.Injective (X.fromSpecStalk w) := (X.fromSpecStalk w).isEmbedding.injective
  have key : ∀ P : PrimeSpectrum (X.presheaf.stalk w),
      IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w ⊔ Ideal.span {a} ≤ P.asIdeal →
        X.fromSpecStalk w P = w := by
    intro P hPle
    set x := X.fromSpecStalk w P with hx
    have hxw : x ⤳ w := by
      have : x ∈ Set.range (X.fromSpecStalk w) := ⟨P, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have hxz : x ∈ closure ({z} : Set X) :=
      (stalk_le_iff_mem_closure z w P).1 (le_trans le_sup_left hPle)
    have haP : a ∈ P.asIdeal :=
      hPle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
    have hxy : x ∈ closure ({y.1} : Set X) := by
      set a' := (X.presheaf.stalkSpecializes hxw).hom a with ha'
      have hf : algebraMap (X.presheaf.stalk x) X.functionField a' =
          algebraMap (X.presheaf.stalk w) X.functionField a :=
        KLOS.algebraMap_stalkSpecializes hxw a
      have hf0 : algebraMap (X.presheaf.stalk w) X.functionField a ≠ 0 := by
        intro h; rw [h] at hay; simp at hay
      have ha'0 : a' ≠ 0 := by
        intro h; rw [h, map_zero] at hf; exact hf0 hf.symm
      have hnu : ¬ KLOS.IsUnitAt x (algebraMap (X.presheaf.stalk x) X.functionField a') := by
        rw [KLOS.isUnitAt_algebraMap_iff ha'0]
        have hpt : Spec.map (X.presheaf.stalkSpecializes hxw)
            (IsLocalRing.closedPoint _) = P := by
          apply (X.fromSpecStalk w).isEmbedding.injective
          change (Spec.map (X.presheaf.stalkSpecializes hxw) ≫ X.fromSpecStalk w)
            (IsLocalRing.closedPoint _) = x
          rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.fromSpecStalk_closedPoint]
        have hmem : a' ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
          have : a ∈ (Spec.map (X.presheaf.stalkSpecializes hxw)
              (IsLocalRing.closedPoint _)).asIdeal := by rw [hpt]; exact haP
          exact this
        exact (IsLocalRing.mem_maximalIdeal _).1 hmem
      obtain ⟨c, hc1, hxc, hfc, hnuc⟩ := KLOS.exists_coheight_one_of_not_isUnitAt
        (KLOS.algebraMap_mem_loc x a') (by rw [hf]; exact hf0) hnu
      have hpos : 0 < X.ord (algebraMap (X.presheaf.stalk w) X.functionField a) c := by
        rw [← hf]
        refine lt_of_le_of_ne (KLOS.ord_nonneg_of_mem_loc hc1 hfc) fun h => hnuc ?_
        exact (KLOS.ord_eq_zero_iff_isUnitAt hc1 hfc (by rw [hf]; exact hf0)).1 h.symm
      have hcw : w ∈ closure ({c} : Set X) :=
        specializes_iff_mem_closure.1 ((specializes_iff_mem_closure.2 hxc).trans hxw)
      have := ha ⟨c, hc1⟩ hcw
      by_cases hcy : (⟨c, hc1⟩ : CodimOne X) = y
      · rw [← hcy]; exact hxc
      · rw [if_neg hcy] at this
        simp only at this
        omega
    have hle : closure ({w} : Set X) ≤ closure ({x} : Set X) :=
      closure_minimal (by simpa using specializes_iff_mem_closure.1 hxw) isClosed_closure
    have hsub : closure ({x} : Set X) ⊆ closure ({z} : Set X) ∩ closure ({y.1} : Set X) :=
      closure_minimal (by simpa using ⟨hxz, hxy⟩) (isClosed_closure.inter isClosed_closure)
    have h3 := hmax.2 ⟨isIrreducible_singleton.closure, hsub⟩ hle
    exact (hxw.antisymm (specializes_iff_mem_closure.2 (h3 (subset_closure rfl)))).eq
  apply le_antisymm
  · exact (IsLocalRing.maximalIdeal.isMaximal _).isPrime.isRadical.radical_le_iff.2
      (sup_le (by
        have := (stalk_le_iff_mem_closure z w (IsLocalRing.closedPoint (X.presheaf.stalk w))).2
          (by rw [hclosed]; exact hwz)
        exact this) ((Ideal.span_singleton_le_iff_mem _).2 ham))
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hPle, hPp⟩
    have h1 := key ⟨P, hPp⟩ hPle
    have h2 : (⟨P, hPp⟩ : PrimeSpectrum (X.presheaf.stalk w)) =
        IsLocalRing.closedPoint (X.presheaf.stalk w) := hinj (h1.trans hclosed.symm)
    have h3 : P = IsLocalRing.maximalIdeal (X.presheaf.stalk w) :=
      congrArg PrimeSpectrum.asIdeal h2
    exact h3.ge

/-- (E2) Under the hypotheses of (E1), if `z ∉ closure {y}` then `a ∉ J_w`. (If `a ∈ J_w` then
`J_w` is a prime with radical `m_w` by (E1), so `J_w = m_w`, i.e. `z = w ∈ closure {y}`.) -/
theorem notMem_stalk_integralComponentAt [IsNormal X] (z w : X) (hwz : w ∈ closure ({z} : Set X))
    (y : CodimOne X) (hzy : z ∉ closure ({y.1} : Set X))
    (hmax : Maximal (fun S : Set X => IsIrreducible S ∧
      S ⊆ closure ({z} : Set X) ∩ closure ({y.1} : Set X)) (closure ({w} : Set X)))
    (a : X.presheaf.stalk w)
    (ha : ∀ y' : CodimOne X, w ∈ closure ({y'.1} : Set X) →
      X.ord (algebraMap (X.presheaf.stalk w) X.functionField a) y'.1 = if y' = y then 1 else 0) :
    a ∉ IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w := by
  intro haJ
  have hJp : (IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w).IsPrime :=
    KLOS.Lift6410.SP.isPrime_stalk_integralComponentAt z w hwz
  have hwy : w ∈ closure ({y.1} : Set X) :=
    (hmax.prop.2 (subset_closure (Set.mem_singleton w))).2
  have hrad := radical_stalk_sup_span_eq_max z w hwz y hmax a ha
  rw [sup_eq_left.2 ((Ideal.span_singleton_le_iff_mem _).2 haJ), hJp.isRadical.radical] at hrad
  have hzw : z ⤳ w := specializes_iff_mem_closure.2 hwz
  obtain ⟨Pz, hPz⟩ : z ∈ Set.range (X.fromSpecStalk w) := by
    rw [Scheme.range_fromSpecStalk]; exact hzw
  have hJle : IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w ≤ Pz.asIdeal :=
    (stalk_le_iff_mem_closure z w Pz).2 (by rw [hPz]; exact subset_closure rfl)
  have hPzeq : Pz = IsLocalRing.closedPoint (X.presheaf.stalk w) := by
    apply PrimeSpectrum.ext
    exact le_antisymm (IsLocalRing.le_maximalIdeal Pz.isPrime.ne_top) (by show IsLocalRing.maximalIdeal _ ≤ _; rw [← hrad]; exact hJle)
  have hzeq : z = w := by
    rw [← hPz, hPzeq]; exact Scheme.fromSpecStalk_closedPoint
  exact hzy (hzeq ▸ hwy)

/-- (E4) A function `a ∈ F` with `ord_y a = 1 = fibreMult` has divisor `[y]` near any point `w` of
`closure {y}` outside the base locus, when the fibre through `y` is irreducible. (Compare the proof of
`KLOS.Pdeg.isCartierAt_fibreDiv`: all vertical prime divisors through `w` lie over one place, and
`ord_{y'} a` vanishes for non-vertical `y'` because `a, a⁻¹ ∈ F ⊆ 𝒪_{y'}`.) -/
theorem ord_eq_near [IsNormal X] (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) (y : CodimOne X) (hyv : pVertical f F y)
    (hsub : (pComponents f F y).Subsingleton)
    (he : letI := functionFieldAlgebra f; fibreMult F y = 1) (w : X)
    (hwy : w ∈ closure ({y.1} : Set X)) (hwB : w ∉ pBase f F) (a : X.functionField)
    (haF : letI := functionFieldAlgebra f; a ∈ F) (hord : X.ord a y.1 = 1) :
    ∀ y' : CodimOne X, w ∈ closure ({y'.1} : Set X) → X.ord a y'.1 = if y' = y then 1 else 0 := by
  letI := functionFieldAlgebra f
  intro y' hwy'
  by_cases hyy : y' = y
  · subst hyy; rw [if_pos rfl]; exact hord
  rw [if_neg hyy]
  have ha0 : a ≠ 0 := by rintro rfl; simp at hord
  by_cases hv : pVertical f F y'
  · exfalso
    by_cases hr : pRing f F y.1 = pRing f F y'.1
    · exact hyy (hsub ⟨hv, hr.symm⟩ ⟨hyv, rfl⟩)
    · have := pFibre_inter_eq_pBase hX F hF hyv hv hr
      apply hwB
      rw [← this]
      exact ⟨KLOS.Pdeg.mem_pencilFibre_of_mem_closure F hwy,
        KLOS.Pdeg.mem_pencilFibre_of_mem_closure F hwy'⟩
  · have hring : pencilRing F y'.1 = F.toSubalgebra.toSubring := by
      by_contra h; exact hv h
    have h1 : 0 ≤ X.ord a y'.1 :=
      (KLOS.Pdeg.mem_pencilRing_iff_ord F y' haF ha0).1 (by rw [hring]; exact haF)
    have h2 : 0 ≤ X.ord a⁻¹ y'.1 :=
      (KLOS.Pdeg.mem_pencilRing_iff_ord F y' (F.inv_mem haF) (inv_ne_zero ha0)).1
        (by rw [hring]; exact F.inv_mem haF)
    rw [KLOS.ord_inv ha0] at h2
    omega

end KLOS.Lift6410.G2

end
