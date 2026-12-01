module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.G2.P
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.G2.R
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.G2.E
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.G2.ModelFacts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.G2.Helpers
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RestrictionLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.FibreMultOne

set_option maxSynthPendingDepth 3

/-!
# G2: generic reducedness of `Z ∩ fibre`, assembled from tasks P (models), R (ring-level reducedness
and transfer to stalks), E (local algebra at a component) and the helpers.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open scoped TensorProduct

universe u

namespace KLOS.Lift6410.G2

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem fibreDiv_eq_ite (F : PencilField f) (y : CodimOne X) (hyv : pVertical f F y)
    (hsub : (pComponents f F y).Subsingleton)
    (he : letI := functionFieldAlgebra f; fibreMult F y = 1) :
    letI := functionFieldAlgebra f
    ∀ y' : CodimOne X, fibreDiv F y y' = if y' = y then 1 else 0 := by
  letI := functionFieldAlgebra f
  intro y'
  unfold fibreDiv
  by_cases h : y' = y
  · subst h; simp [hyv, he]
  · have : ¬ (IsVertical F y' ∧ pencilRing F y'.1 = pencilRing F y.1) := by
      rintro ⟨h1, h2⟩
      exact h (hsub ⟨h1, h2⟩ ⟨hyv, rfl⟩)
    simp [this, h]

theorem exists_reduced_trace_proof (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) (hFc : F.IsRelClosed f) (s : ℕ) (z : X)
    (hz : height z = ((s + 1 : ℕ) : ℕ∞))
    (hzv : ∀ y : CodimOne X, pVertical f F y → z ∉ closure ({y.1} : Set X))
    (hzB : ∀ b ∈ closure ({z} : Set X) ∩ pBase f F,
      ∃ w : X, z ⤳ w ∧ w ⤳ b ∧ w ≠ z ∧ w ≠ b) :
    letI := functionFieldAlgebra f
    ∃ Ex : Set (CodimOne X), Ex.Finite ∧ ∀ y : CodimOne X, pVertical f F y → y ∉ Ex →
      fibreMult F y = 1 →
      ∀ w : X, height w = (s : ℕ∞) → w ∈ closure ({z} : Set X) → w ∈ closure ({y.1} : Set X) →
        ∀ g : X.presheaf.stalk w,
          (∀ y' : CodimOne X, w ∈ closure ({y'.1} : Set X) →
            X.ord (algebraMap (X.presheaf.stalk w) X.functionField g) y'.1 = fibreDiv F y y') →
          g ∉ IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w ∧
          Module.length (X.presheaf.stalk w) (X.presheaf.stalk w ⧸
            (Ideal.span {g} ⊔ IdealSheafData.stalk (Stacks.Chow.integralComponentAt z) w)) = 1 := by
  letI := functionFieldAlgebra f
  haveI := hX.charZero
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : QuasiCompact f := inferInstance
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := {}
  obtain ⟨U, hzU, hU, A, hAfg, hAB, hAF, hAfr⟩ := exists_model_at F hF z hzv
  haveI : Nonempty U := ⟨⟨z, hzU⟩⟩
  have hηU : genericPoint X ∈ U :=
    (genericPoint_spec X).specializes (Set.mem_univ z) |>.mem_open U.isOpen hzU
  have hBfg := KLOS.Irred.secSub_fg f inferInstance U hU
  letI : Algebra A (KLOS.Irred.secSub f U) := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : Algebra.FiniteType A (KLOS.Irred.secSub f U) := KLOS.Irred.finiteType_of_le A _ hAB hBfg
  haveI : Algebra.FiniteType k A := ⟨(Subalgebra.fg_top A).mpr hAfg⟩
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI hq := KLOS.Irred.secQ_isPrime f U hU z hzU
  have hq0 := comap_secQ_bot F z hzv U hzU hU A hAF hAB
  obtain ⟨aZ, haZ, hredZ⟩ := exists_basicOpen_reduced_quot A (KLOS.Irred.secSub f U) hAB hAfg hBfg F
    hAF hAfr (KLOS.Irred.secQ f U hU z hzU) hq0
  obtain ⟨aB, haB, hsubB⟩ := Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus A
    (KLOS.Irred.secSub f U) (FM1.generic_mem_reduced A _ hAB F hAF hAfr)
  have htr : Algebra.trdeg k F = 1 := hF
  set a : A := aZ * aB with ha_def
  have ha0 : a ≠ 0 := mul_ne_zero haZ haB
  -- the finitely many exceptional prime divisors
  set S : Set (Ideal (KLOS.Irred.secSub f U)) := ⋃ p ∈ {p : Ideal A | p.IsPrime ∧ p ≠ ⊥ ∧ a ∈ p},
    {q : Ideal (KLOS.Irred.secSub f U) | q.IsPrime ∧ Ideal.height q = 1 ∧
      q.comap (Subalgebra.inclusion hAB) = p} with hS
  have hSfin : S.Finite :=
    (KLOS.Irred.finite_primes_containing A hAfg F hAF hAfr htr a ha0).biUnion fun p hp =>
      KLOS.Irred.finite_heightOne_over A _ hAB hBfg p hp.2.1
  let Qf : CodimOne X → Ideal (KLOS.Irred.secSub f U) := fun y =>
    if h : y.1 ∈ U then KLOS.Irred.secQ f U hU y.1 h else ⊥
  set E2 : Set (CodimOne X) := {y | y.1 ∈ U ∧ Qf y ∈ S} with hE2
  have hE2fin : E2.Finite := by
    refine Set.Finite.of_finite_image (f := Qf) (hSfin.subset ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩; exact hy.2
    · intro y hy y' hy' h
      have h1 : y.1 ∈ U := hy.1
      have h2 : y'.1 ∈ U := hy'.1
      simp only [Qf, dif_pos h1, dif_pos h2] at h
      exact Subtype.ext (KLOS.Irred.secQ_injOn f U hU _ _ h1 h2 h)
  have hE1fin : {y : CodimOne X | y.1 ∉ U}.Finite :=
    ((KLOS.Irred.finite_codimOne_compl U hηU).preimage Subtype.val_injective.injOn).subset
      fun y hy => ⟨y.2, hy⟩
  have hE3fin := KLOS.finite_reducible hX F hF hFc
  have hWfin := finite_height_compl s z hz U hzU
  have hE4fin := finite_vertical_through hX F hF _ hWfin
  refine ⟨{y | y.1 ∉ U} ∪ E2 ∪ {y | pVertical f F y ∧ ¬ (pComponents f F y).Subsingleton} ∪
    {y | pVertical f F y ∧ ∃ w ∈ {w : X | height w = (s : ℕ∞) ∧ w ∈ closure ({z} : Set X) ∧ w ∉ U},
      w ∈ closure ({y.1} : Set X) ∧ w ∉ pBase f F}, ((hE1fin.union hE2fin).union hE3fin).union hE4fin, ?_⟩
  intro y hyv hyEx he w hwh hwz hwy g hg
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at hyEx
  obtain ⟨⟨⟨hE1, hE2'⟩, hE3⟩, hE4⟩ := hyEx
  have hyU : y.1 ∈ U := not_not.1 hE1
  have hwB : w ∉ pBase f F := notMem_pBase_of_height F s z w hz hwh hwz hzB
  have hwU : w ∈ U := by
    by_contra h
    exact hE4 ⟨hyv, w, ⟨hwh, hwz, h⟩, hwy, hwB⟩
  have hsub : (pComponents f F y).Subsingleton := by
    by_contra h; exact hE3 ⟨hyv, h⟩
  have hzy : z ∉ closure ({y.1} : Set X) := hzv y hyv
  have hmax := maximal_closure_of_height s z w y.1 hz hwh hwz hwy hzy
  set p := (KLOS.Irred.secQ f U hU y.1 hyU).comap (Subalgebra.inclusion hAB) with hp_def
  haveI hQy := KLOS.Irred.secQ_isPrime f U hU y.1 hyU
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  have hp0 : p ≠ ⊥ := comap_ne_bot F U hU y hyU hyv A hAF hAfr hAB
  haveI hpmax : p.IsMaximal := isMaximal_of_ne_bot A hAfg F hAF hAfr htr p hp0
  have hap : a ∉ p := by
    intro hap
    exact hE2' ⟨hyU, by
      have : Qf y ∈ S := by
        simp only [Qf, dif_pos hyU]
        exact Set.mem_biUnion (x := p) ⟨inferInstance, hp0, hap⟩
          ⟨hQy, KLOS.Irred.secQ_height f U hU y.1 hyU y.2, rfl⟩
      exact this⟩
  have haZp : aZ ∉ p := fun h => hap (Ideal.mul_mem_right _ _ h)
  have haBp : aB ∉ p := fun h => hap (Ideal.mul_mem_left _ _ h)
  have hredB : IsReduced (KLOS.Irred.secSub f U ⊗[A]
      ((KLOS.Irred.secQ f U hU y.1 hyU).comap (algebraMap A (KLOS.Irred.secSub f U))).ResidueField) := by
    have hmem := hsubB (show (⟨p, inferInstance⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen aB from haBp)
    exact hmem _ (Ideal.ker_algebraMap_residueField _)
  obtain ⟨a1, ha1p, hord1⟩ := exists_mem_ord_one U hU y hyU A hAB hp0 hredB
  have ha10 : (a1 : X.functionField) ≠ 0 := by
    intro h; rw [h, Scheme.ord_zero] at hord1; exact zero_ne_one hord1
  have ha1F : (a1 : X.functionField) ∈ F := hAF a1.2
  have hdiv := ord_eq_near hX F hF y hyv hsub he w hwy hwB (a1 : X.functionField) ha1F hord1
  have hloc_w := KLOS.Irred.secQ_stalk f U hU w hwU
  have hmemB : ∀ b : KLOS.Irred.secSub f U, (b : X.functionField) ∈
      (algebraMap (X.presheaf.stalk w) X.functionField).range := fun b =>
    (hloc_w _).mpr ⟨b, 1, fun h => (KLOS.Irred.secQ_isPrime f U hU w hwU).ne_top
      ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  obtain ⟨a1', ha1'⟩ := hmemB ⟨a1, hAB a1.2⟩
  have ha1'0 : algebraMap (X.presheaf.stalk w) X.functionField a1' ≠ 0 := by
    rw [ha1']; exact ha10
  have hdvd : ∀ a ∈ p, ∃ r : X.presheaf.stalk w,
      algebraMap (X.presheaf.stalk w) X.functionField r * (a1 : X.functionField) = (a : X.functionField) := by
    intro a ha
    by_cases ha0' : (a : X.functionField) = 0
    · exact ⟨0, by simp [ha0']⟩
    obtain ⟨a', ha'⟩ := hmemB ⟨a, hAB a.2⟩
    have ha'0 : algebraMap (X.presheaf.stalk w) X.functionField a' ≠ 0 := by
      rw [ha']; exact ha0'
    have hd := RL.dvd_of_ord_le w a' a1' ha'0 ha1'0 (fun y0 hy0 hy0w => by
      have hcl : w ∈ closure ({y0} : Set X) := specializes_iff_mem_closure.1 hy0w
      rw [ha1', hdiv ⟨y0, hy0⟩ hcl]
      split_ifs with hh
      · have : y0 = y.1 := congrArg Subtype.val hh
        subst this
        rw [ha']
        exact one_le_ord_of_mem_comap U hU y hyU A hAB a ha ha0'
      · have hnn : (algebraMap (X.presheaf.stalk w) X.functionField a') ∈
            (algebraMap (X.presheaf.stalk y0) X.functionField).range :=
          Scheme.range_algebraMap_stalk_le_of_specializes hy0w ⟨a', rfl⟩
        have := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord hy0 ha'0).1 hnn
        exact this)
    obtain ⟨r, hr⟩ := hd
    refine ⟨r, ?_⟩
    rw [← ha', hr, map_mul, ha1']
    ring
  have hredQ := isReduced_stalk_quot U hU z w y.1 hzU hwU hyU hwz hwy A hAB p rfl
    (hredZ p haZp) a1 ha1p a1' ha1' hdvd
  have hord_a1 : ∀ y' : CodimOne X, w ∈ closure ({y'.1} : Set X) →
      X.ord (algebraMap (X.presheaf.stalk w) X.functionField a1') y'.1 = if y' = y then 1 else 0 := by
    intro y' hy'
    rw [ha1']; exact hdiv y' hy'
  have hrad := radical_stalk_sup_span_eq_max z w hwz y hmax a1' hord_a1
  have hlen := length_eq_one_of_radical_eq_max _ hrad hredQ
  have hgdiv : ∀ y' : CodimOne X, w ∈ closure ({y'.1} : Set X) →
      X.ord (algebraMap (X.presheaf.stalk w) X.functionField g) y'.1 = if y' = y then 1 else 0 := by
    intro y' hy'
    rw [hg y' hy', fibreDiv_eq_ite F y hyv hsub he]
  have hg0 : algebraMap (X.presheaf.stalk w) X.functionField g ≠ 0 := by
    intro h0
    have := hgdiv y hwy
    rw [h0, Scheme.ord_zero, if_pos rfl] at this
    exact zero_ne_one this
  have hspan : Ideal.span {g} = Ideal.span {a1'} :=
    RL.span_eq_of_ord_eq w g a1' hg0 ha1'0 (fun y0 hy0 hy0w => by
      have hcl : w ∈ closure ({y0} : Set X) := specializes_iff_mem_closure.1 hy0w
      rw [hgdiv ⟨y0, hy0⟩ hcl, hord_a1 ⟨y0, hy0⟩ hcl])
  refine ⟨notMem_stalk_integralComponentAt z w hwz y hzy hmax g hgdiv, ?_⟩
  rw [hspan, sup_comm]
  exact hlen

end KLOS.Lift6410.G2

end
