
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Central
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.ChartProjHom
import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Variants
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MonicRows
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.MonicEvenExcision
import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.HcOne
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.OpenClosedExcision
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModulesCurves.CompactSupportClosure
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModulesCurves.SepClosedPointModuleCohomologyVanishing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Concentration for the monic interval (node MON-a)

`H^i_c(U, L) = 0` for `i ≠ t` on the monic interval
`U = U_{fibrePoly (rootsNorm αs t) 1} = {h ∈ 𝔸^t : ∏_α (h(α) + α^t) ≠ 0}`, `m = #αs`, `t ≤ m`.

The monic interval is the affine chart `x₀ ≠ 0` of the complement in `ℙ^t` of the general-position
arrangement with forms `x₀` and `ℓ_α = α^t x₀ + ∑_{j<t} α^j x_{j+1}` (`α ∈ αs`)
(`monicRow`, `monicOddArr`, `monicEvenArr`).

* `m` odd: all `m + 1` forms with exponent `1`; `GenPosArrangement.isZero_Hc_affine_of_ne`.
* `m` even, `0 < t < m`: the arrangement `monicEvenArr` of the `m` forms `ℓ_α` alone; `L` is the
  restriction of its Kummer sheaf to the complement of `H_∞`, and the excision sequence for
  `U ⊂ A'.U ⊃ A'.U ∩ H_∞` with `A'.U ∩ H_∞ = (vandermondeArrangement).U ⊂ ℙ^{t-1}` gives the
  vanishing from concentration of both.
* `m` even, `t = 0` (`U = Spec k`) and `t = m` (`U ≅ 𝔾_m^m`): treated separately.
-/

section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial

namespace ChowlaDraft
namespace LocalModel

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The coefficient vectors of the forms `x₀` (index `0`) and `ℓ_α` (`α ∈ αs`, index `i + 1`). -/
noncomputable def monicOddForm (αs : Multiset k) (t : ℕ) :
    Fin (Multiset.card αs + 1) → Fin (t + 1) → k :=
  Fin.cases (Pi.single 0 1) (fun i : Fin (Multiset.card αs) => monicRow t (vdPt αs i))

/-- The Vandermonde points attached to a duplicate-free multiset `αs` are pairwise distinct: `vdPt` is injective on indices below the cardinality. -/
theorem vdPt_injOn (αs : Multiset k) (hnd : αs.Nodup) {i j : ℕ} (hi : i < Multiset.card αs)
    (hj : j < Multiset.card αs) (h : vdPt αs i = vdPt αs j) : i = j := by
  have hnd' : αs.toList.Nodup := Multiset.coe_nodup.1 (by simpa using hnd)
  have hlen : αs.toList.length = Multiset.card αs := Multiset.length_toList αs
  simp only [vdPt, dif_pos (show i < αs.toList.length by omega),
    dif_pos (show j < αs.toList.length by omega)] at h
  simpa using (List.Nodup.get_inj_iff hnd').1 h

/-- The point `α` attached to a non-zero index of the odd arrangement. -/
noncomputable def monicPt (αs : Multiset k) (x : Fin (Multiset.card αs + 1)) : k :=
  vdPt αs ((x : ℕ) - 1)

/-- For a non-zero index `x`, the form `monicOddForm αs t x` is the monic (Vandermonde-type) row of the point `monicPt αs x`. -/
theorem monicOddForm_of_ne_zero (αs : Multiset k) (t : ℕ) {x : Fin (Multiset.card αs + 1)}
    (hx : x ≠ 0) : monicOddForm αs t x = monicRow t (monicPt αs x) := by
  obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.2 hx
  simp [monicOddForm, monicPt]

/-- On non-zero indices, `monicPt` is injective when `αs` has no repeated elements. -/
theorem monicPt_injOn (αs : Multiset k) (hnd : αs.Nodup) {x y : Fin (Multiset.card αs + 1)}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : monicPt αs x = monicPt αs y) : x = y := by
  have hx' : (x : ℕ) ≠ 0 := fun h => hx (Fin.ext h)
  have hy' : (y : ℕ) ≠ 0 := fun h => hy (Fin.ext h)
  have := vdPt_injOn αs hnd (by have := x.2; omega) (by have := y.2; omega) h
  exact Fin.ext (by omega)

/-- General position of the odd arrangement: any `≤ t + 1` of the vectors `e₀`, `monicRow t α`
(`α ∈ αs`) are independent. -/
theorem monicOdd_genPos (αs : Multiset k) (hnd : αs.Nodup) (t : ℕ)
    (s : Finset (Fin (Multiset.card αs + 1))) (hs : s.card ≤ t + 1) :
    LinearIndependent k (fun i : s => monicOddForm αs t i) := by
  classical
  by_cases h0 : (0 : Fin (Multiset.card αs + 1)) ∈ s
  · let ι := ↥(s.erase 0)
    have hcard : Fintype.card ι ≤ t := by
      simp only [ι, Fintype.card_coe, Finset.card_erase_of_mem h0]; omega
    have hli := linearIndependent_monicRow_option (fun i : ι => monicPt αs i.1)
      (fun x y h => Subtype.ext (monicPt_injOn αs hnd (Finset.mem_erase.1 x.2).1
        (Finset.mem_erase.1 y.2).1 h)) t hcard
    let f : s → Option ι := fun x =>
      if h : x.1 = 0 then none else some ⟨x.1, Finset.mem_erase.2 ⟨h, x.2⟩⟩
    have hf : Function.Injective f := by
      intro x y hxy
      by_cases hx : x.1 = 0 <;> by_cases hy : y.1 = 0 <;> simp [f, hx, hy] at hxy
      · exact Subtype.ext (hx.trans hy.symm)
      · exact Subtype.ext (Subtype.mk.inj hxy)
    convert hli.comp f hf using 1
    funext x
    by_cases hx : x.1 = 0
    · simp [f, hx, monicOddForm]
    · simp [f, hx, monicOddForm_of_ne_zero αs t hx]
  · have hli := linearIndependent_monicRow (fun x : s => monicPt αs x.1)
      (fun x y h => Subtype.ext (monicPt_injOn αs hnd (fun h => h0 (h ▸ x.2))
        (fun h => h0 (h ▸ y.2)) h)) t (by simpa using hs)
    convert hli using 1
    funext x
    exact monicOddForm_of_ne_zero αs t (fun h => h0 (h ▸ x.2))

/-- General position of the even arrangement: any `≤ t + 1` of the vectors `monicRow t α`
(`α ∈ αs`) are independent. -/
theorem monicEven_genPos (αs : Multiset k) (hnd : αs.Nodup) (t : ℕ)
    (htm : t < Multiset.card αs)
    (s : Finset (Fin (Multiset.card αs - 1 + 1))) (hs : s.card ≤ t + 1) :
    LinearIndependent k (fun i : s => monicRow t (vdPt αs i)) := by
  refine linearIndependent_monicRow (fun x : s => vdPt αs (x.1 : ℕ)) (fun x y h => ?_) t
    (by simpa using hs)
  exact Subtype.ext (Fin.ext (vdPt_injOn αs hnd (by have := x.1.2; omega)
    (by have := y.1.2; omega) h))

/-- The arrangement in `ℙ^t` of the forms `x₀` (index `0`) and `ℓ_α` (`α ∈ αs`), `m = #αs` odd,
all exponents `1` (so the exponent sum `m + 1` is even). -/
noncomputable def monicOddArr (αs : Multiset k) (hnd : αs.Nodup) {t : ℕ}
    (htd : t ≤ Multiset.card αs) (hodd : Odd (Multiset.card αs)) :
    GenPosArrangement k t (Multiset.card αs) where
  form := monicOddForm αs t
  genPos s hs := monicOdd_genPos αs hnd t s hs
  le_r := htd
  exponent _ := 1
  odd_exponent _ := odd_one
  even_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hodd.add_one

/-- The arrangement in `ℙ^t` of the `m = #αs` forms `ℓ_α` alone (`m` even, `t < m`),
all exponents `1`. -/
noncomputable def monicEvenArr (αs : Multiset k) (hnd : αs.Nodup) {t : ℕ}
    (htm : t < Multiset.card αs) (heven : Even (Multiset.card αs)) :
    GenPosArrangement k t (Multiset.card αs - 1) where
  form i := monicRow t (vdPt αs i)
  genPos s hs := monicEven_genPos αs hnd t htm s hs
  le_r := by omega
  exponent _ := 1
  odd_exponent _ := odd_one
  even_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : Multiset.card αs - 1 + 1 = Multiset.card αs := by omega
    rw [this]; exact_mod_cast heven

/-- Reindexing identity: the product of `f` over the Vandermonde points `vdPt αs i` equals the product of `f` over the multiset `αs`. -/
theorem prod_vdPt {M : Type*} [CommMonoid M] (αs : Multiset k) (f : k → M) :
    ∏ i : Fin (Multiset.card αs), f (vdPt αs i) = (αs.map f).prod := by
  have hlen : αs.toList.length = Multiset.card αs := Multiset.length_toList αs
  have h1 : List.ofFn (fun i : Fin (Multiset.card αs) => vdPt αs i.val) = αs.toList := by
    refine List.ext_get (by simp) fun n h1 h2 => ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, vdPt]
    rw [dif_pos (by omega)]
  calc ∏ i : Fin (Multiset.card αs), f (vdPt αs i)
      = (Finset.univ.val.map fun i : Fin (Multiset.card αs) => f (vdPt αs i)).prod := rfl
    _ = ((List.ofFn fun i : Fin (Multiset.card αs) => f (vdPt αs i) : List M) : Multiset M).prod := by
        rw [Fin.univ_val_map]
    _ = (αs.map f).prod := by
        have h2 : (List.ofFn fun i : Fin (Multiset.card αs) => f (vdPt αs i)) =
            (List.ofFn fun i : Fin (Multiset.card αs) => vdPt αs i.val).map f := by
          rw [List.map_ofFn]; rfl
        rw [h2, h1, ← Multiset.map_coe, Multiset.coe_toList]

/-- The product of the dehomogenised forms `α^t + ∑_{j<t} α^j x_j` over the enumeration `vdPt` of
`αs` is the monic fibre polynomial. -/
theorem prod_monicRow_affine (αs : Multiset k) (t : ℕ) :
    ∏ i : Fin (Multiset.card αs),
      (C (monicRow t (vdPt αs i) 0) +
        ∑ j : Fin t, C (monicRow t (vdPt αs i) j.succ) * X j : MvPolynomial (Fin t) k) =
      fibrePoly (rootsNorm αs t) 1 := by
  rw [prod_vdPt αs (fun α => (C (monicRow t α 0) +
        ∑ j : Fin t, C (monicRow t α j.succ) * X j : MvPolynomial (Fin t) k))]
  simp only [fibrePoly, rootsNorm, map_multiset_prod, Multiset.map_map, Function.comp_def]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ => ?_)
  simp [linForm, monicRow, Fin.snoc, add_comm]

/-- The affine equation of the odd arrangement is the monic fibre polynomial:
`∏_α (α^t + ∑_{j<t} α^j x_j) = fibrePoly (rootsNorm αs t) 1`. -/
theorem monicOddArr_affineProd (αs : Multiset k) (hnd : αs.Nodup) {t : ℕ}
    (htd : t ≤ Multiset.card αs) (hodd : Odd (Multiset.card αs)) :
    (monicOddArr αs hnd htd hodd).affineProd = fibrePoly (rootsNorm αs t) 1 := by
  rw [← prod_monicRow_affine]
  simp [GenPosArrangement.affineProd, GenPosArrangement.affineForm, monicOddArr, monicOddForm]

/-- The zeroth linear form of the odd monic arrangement is the coordinate form `x₀` (the standard basis vector `Pi.single 0 1`), as required by the chart lemmas. -/
theorem monicOddArr_form_zero (αs : Multiset k) (hnd : αs.Nodup) {t : ℕ}
    (htd : t ≤ Multiset.card αs) (hodd : Odd (Multiset.card αs)) :
    (monicOddArr αs hnd htd hodd).form 0 = Pi.single 0 1 := by
  simp [monicOddArr, monicOddForm]

/-- The chart isomorphism of `exists_iso_principalOpen` can be chosen
so that its inverse is the dehomogenisation map `x ↦ [1 : x]`, `A.projMap`. -/
theorem exists_iso_principalOpen_inv_eq_projMap {t r : ℕ} (A : GenPosArrangement k t r)
    (hA : A.form 0 = Pi.single 0 1) (hr : t ≤ r) :
    ∃ (e : A.U ≅ Spec (.of (PrincipalOpenRing k t A.affineProd)))
      (_ : e.hom ≫ specStructureMap k (PrincipalOpenRing k t A.affineProd) = A.toSpec),
      e.inv = A.projMap (isUnit_aeval_chartPt_prodForm A hA) := by
  classical
  let P : MvPolynomial (Fin (t + 1)) k := ∏ i : Fin r, A.formPoly i.succ
  have hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin (t + 1)) k r := by
    have := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i : Fin r => A.formPoly i.succ)
      (fun _ => 1) (fun i _ => A.formPoly_isHomogeneous i.succ)
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa using this
  have hX0 : A.formPoly 0 = MvPolynomial.X 0 := by
    simp [GenPosArrangement.formPoly, hA, Pi.single_apply, Fin.sum_univ_succ]
  have hF : A.prodForm = MvPolynomial.X 0 * P := by
    rw [GenPosArrangement.prodForm, Fin.prod_univ_succ, hX0]
  have hG : ProjChart.dehom k t P = A.affineProd := by
    simp only [P, map_prod, GenPosArrangement.dehom_formPoly, GenPosArrangement.affineProd]
  have hx := isUnit_aeval_chartPt_prodForm A hA
  have hbij : Function.Bijective (A.projHom hx) := bijective_projHomAux hP hF hG hx
  let σ := RingEquiv.ofBijective (A.projHom hx) hbij
  haveI : IsIso (A.projMap hx) := by
    unfold GenPosArrangement.projMap
    haveI : IsIso (Spec.map (CommRingCat.ofHom (A.projHom hx))) :=
      inferInstanceAs (IsIso (Spec.map σ.toCommRingCatIso.hom))
    infer_instance
  refine ⟨(asIso (A.projMap hx)).symm, ?_, rfl⟩
  have h := A.projMap_toSpec hx
  simp only [asIso_inv, Iso.symm_hom]
  change inv (A.projMap hx) ≫ Spec.map (CommRingCat.ofHom (algebraMap k _)) = _
  rw [← h, IsIso.inv_hom_id_assoc]

/-- Chart + Kummer sheaf for `m` odd and `t ≥ 1`.  Let `A = monicOddArr`.
For the isomorphism `e : A.U ≅ Spec k[x][1/∏ h_α]` of `exists_iso_principalOpen` (dehomogenisation
`x₀ = 1`), the restriction to `A.U` of the Kummer sheaf `L_{∏ h_α}` is a Kummer sheaf of `A`:
the unit `g = ∏ ℓ_α / x₀^m` is odd along every `H_α` and along `H_{x₀}` (`m` odd), and
`isKummerSheaf_of_oddAlong`.  (For `t = 0` the statement is false: `A.U = ℙ^0` is a point and no
sheaf on it is "ramified".) -/
theorem monicOddArr_exists_kummer [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2)
    (αs : Multiset k) (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htd : t ≤ Multiset.card αs) (hodd : Odd (Multiset.card αs)) :
    ∃ (e : (monicOddArr αs hnd htd hodd).U ≅
        Spec (.of (PrincipalOpenRing k t (monicOddArr αs hnd htd hodd).affineProd)))
      (_ : e.hom ≫ specStructureMap k (PrincipalOpenRing k t (monicOddArr αs hnd htd hodd).affineProd)
        = (monicOddArr αs hnd htd hodd).toSpec),
      (monicOddArr αs hnd htd hodd).IsKummerSheaf ℓ
        ((etaleModuleRestriction.{u, 0} (ZMod ℓ) e.hom).obj
          (Kummer.kummerSheaf k ℓ (monicOddArr αs hnd htd hodd).affineProd hk)) := by
  set A := monicOddArr αs hnd htd hodd with hAdef
  have hA : A.form 0 = Pi.single 0 1 := monicOddArr_form_zero αs hnd htd hodd
  obtain ⟨e, he, hinv⟩ := exists_iso_principalOpen_inv_eq_projMap A hA htd
  refine ⟨e, he, ?_⟩
  have hx := isUnit_aeval_chartPt_prodForm A hA
  have h2 : IsUnit (2 : Γ(A.U, ⊤)) := A.isUnit_two_gamma hk
  obtain ⟨m', hm'⟩ := hodd.add_one
  have key := A.ΓSpecIso_projMap_gUnit hx (m := m') (by omega)
  have h0 : aeval (chartPt k t A.affineProd) (A.formPoly 0) = 1 := by
    rw [aeval_chartPt_formPoly]
    simp [GenPosArrangement.affineForm, hA, Pi.single_apply, Fin.succ_ne_zero]
  rw [h0, one_pow, one_pow, mul_one, aeval_chartPt_prodForm A hA, ← hinv] at key
  obtain ⟨L, hcov, ⟨hiso⟩⟩ := exists_kummerSheaf_pullback_aux (ℓ := ℓ) A hℓ2 hk A.affineProd e.inv
    A.gUnit 1 h2 (by simpa using key)
  obtain ⟨hiso'⟩ := nonempty_restriction_iso_of_iso e _ L ⟨hiso⟩
  refine A.isKummerSheaf_of_oddAlong ℓ A.gUnit h2 (fun i => A.oddAlong_gUnit ht hodd.add_one i) _ ?_
  obtain ⟨c⟩ := hcov
  exact ⟨c ≪≫ biprod.mapIso (Iso.refl _) hiso'.symm⟩

set_option maxHeartbeats 1000000 in
/-- `H^i_c` of a sheaf on a scheme `X` isomorphic (via the structure map) to `Spec k`, `k`
algebraically closed, vanishes for `i ≠ 0`: negative degrees by `isZero_..._of_neg`; in positive
degrees `H^n_c(X, F) = H^n(Z̄, t_! F)` for the closure `Z̄` of `X` in the compactification
(`compactlySupportedCohomologyGroupClosureIso`), and `Z̄ ≅ Spec k` since the open immersion
`X ⟶ Z̄` is also closed (a section of `Z̄ ⟶ Spec k`) and dense. -/
theorem isZero_compactCohomology_of_isIso [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsIso f] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (jc : CompactificationOf (Over.mk f)) (L : EtaleModules.{u, 0} (ZMod ℓ) X) (i : ℤ)
    (hi : i ≠ 0) :
    IsZero ((compactlySupportedCohomologyGroup.{u, 0} k f jc (ZMod ℓ) i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L)) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact isZero_compactlySupportedCohomologyGroup_single_of_neg k f jc (ZMod ℓ) L i h
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let t := (jc.closedImmersion (𝟙 X)).toImage
  let q := jc.closedSpaceι (𝟙 X) ≫ jc.toBase
  have hqt : t ≫ q = f := by
    exact (jc.restrictClosed (𝟙 X)).immersion_toBase.trans (Category.id_comp f)
  have hs : (inv f ≫ t) ≫ q = 𝟙 _ := by rw [Category.assoc, hqt]; simp
  have hcl : IsClosedImmersion (inv f ≫ t) := isClosedImmersion_of_comp_eq_id q _ hs
  have htcl : IsClosedImmersion t := by
    have : t = f ≫ (inv f ≫ t) := by simp
    rw [this]; infer_instance
  have hrange : Set.range t = Set.univ := by
    haveI hqc : QuasiCompact (jc.closedImmersion (𝟙 X)) := by
      change QuasiCompact (𝟙 X ≫ jc.immersion)
      rw [Category.id_comp]
      exact AlgebraicGeometry.CompactificationOf.quasiCompact_immersion jc
    have hd : DenseRange t := by
      exact (AlgebraicGeometry.Scheme.instIsDominantToImageOfQuasiCompact
        (jc.closedImmersion (𝟙 X))).denseRange
    exact (htcl.isClosedEmbedding.isClosed_range.closure_eq ▸ hd.closure_range)
  have : IsIso t := isIso_of_isOpenImmersion_of_opensRange_eq_top t
    (by ext x; simp [Scheme.Hom.opensRange, hrange])
  have : IsIso q := by
    have : q = inv t ≫ f := by rw [IsIso.eq_inv_comp]; exact hqt
    rw [this]; infer_instance
  refine IsZero.of_iso ?_ (compactlySupportedCohomologyGroupClosureIso jc (ZMod ℓ) (m + 1) L)
  exact IsZero.of_iso
    (TorsionModules.isZero_moduleEtaleCohomology_succ_sepClosedField (Λ := ZMod ℓ) (Ω := k) _ m)
    (TorsionModules.moduleEtaleCohomology_isIntegralHom_iso (ZMod ℓ) q (m + 1) _)

/-- For `t = 0` the monic fibre polynomial is `1`. -/
theorem fibrePoly_rootsNorm_zero (αs : Multiset k) :
    fibrePoly (rootsNorm αs 0) 1 = (1 : MvPolynomial (Fin 0) k) := by
  simp only [fibrePoly, rootsNorm, map_multiset_prod, Multiset.map_map, Function.comp_def]
  refine Multiset.prod_eq_one (fun x hx => ?_)
  obtain ⟨α, _, rfl⟩ := Multiset.mem_map.1 hx
  simp [linForm, Fin.snoc]

/-- For `t = 0` (so `U = Spec k`): `H^i_c` vanishes for `i ≠ 0`. -/
theorem subsingleton_Hc_monic_of_odd_zero [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2)
    {αs : Multiset k} (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs 0) 1) hk i) := by
  generalize hG : fibrePoly (rootsNorm αs 0) 1 = G
  have hG1 : G = 1 := hG ▸ fibrePoly_rootsNorm_zero αs
  subst hG1
  have hiso : IsIso (Kummer.toSpec (k := k) (1 : MvPolynomial (Fin 0) k)) := by
    have h1 : Function.Bijective (algebraMap (MvPolynomial (Fin 0) k)
        (PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k))) := by
      have hM : Submonoid.powers (1 : MvPolynomial (Fin 0) k) ≤
          IsUnit.submonoid (MvPolynomial (Fin 0) k) := by
        rintro x ⟨n, rfl⟩; simp
      have := (IsLocalization.atUnits (MvPolynomial (Fin 0) k) _
        (S := PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k)) hM).bijective
      convert this using 1
      funext x
      exact (AlgEquiv.commutes (IsLocalization.atUnits (MvPolynomial (Fin 0) k) _
        (S := PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k)) hM) x).symm
    have h2 : Function.Bijective (algebraMap k (MvPolynomial (Fin 0) k)) :=
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.bijective
    have hb : Function.Bijective (algebraMap k
        (PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k))) := by
      rw [IsScalarTower.algebraMap_eq k (MvPolynomial (Fin 0) k)]
      exact h1.comp h2
    haveI : IsIso (CommRingCat.ofHom (algebraMap k
        (PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k)))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hb
    exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k
        (PrincipalOpenRing k 0 (1 : MvPolynomial (Fin 0) k))))))
  exact ModuleCat.isZero_iff_subsingleton.1
    (isZero_compactCohomology_of_isIso (ℓ := ℓ) (Kummer.toSpec (1 : MvPolynomial (Fin 0) k))
      (Kummer.compactification k _) _ i hi)

/-- **MON-a, `m` odd.** -/
theorem subsingleton_Hc_monic_of_odd [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ}
    (htd : t ≤ Multiset.card αs) (hodd : Odd (Multiset.card αs)) (i : ℤ) (hi : i ≠ t) :
    Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact subsingleton_Hc_monic_of_odd_zero (ℓ := ℓ) hℓ2 hk i (by simpa using hi)
  rw [← monicOddArr_affineProd αs hnd htd hodd]
  obtain ⟨e, he, hL⟩ := monicOddArr_exists_kummer (ℓ := ℓ) hℓ2 hk αs hnd ht htd hodd
  exact ModuleCat.isZero_iff_subsingleton.1
    ((monicOddArr αs hnd htd hodd).isZero_Hc_affine_of_ne ℓ hℓ2 hℓK e he
      (Kummer.kummerSheaf k ℓ (monicOddArr αs hnd htd hodd).affineProd hk) hL
      (Kummer.compactification k _) i hi)

/-- Excision for compactly supported cohomology.  If
`U ⊂ X ⊃ Z` are an open and a closed subscheme of a separated finite type `k`-scheme with
`X = U ⊔ Z` (set-theoretically), `L` a torsion sheaf on `X`, then `H^j_c(X, L) = 0` and
`H^{j-1}_c(Z, L|_Z) = 0` imply `H^j_c(U, L|_U) = 0`.  Proof: the compactly supported excision
triangle `j_! j^* L → L → i_* i^* L` (`OpenClosedSequence.shortExact_extensionByZeroOpenClosed`),
`H_c(X, i_* M) = H_c(Z, M)` (`i` proper), `H_c(X, j_! M) = H_c(U, M)`, and independence of the
compactification. -/
theorem isZero_Hc_open_of_isZero_Hc_closed (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    {X U Z : Scheme.{u}} (fX : X ⟶ Spec (.of k)) (fU : U ⟶ Spec (.of k)) (fZ : Z ⟶ Spec (.of k))
    [LocallyOfFiniteType fX] [QuasiCompact fX] [IsSeparated fX]
    [LocallyOfFiniteType fU] [QuasiCompact fU] [IsSeparated fU]
    [LocallyOfFiniteType fZ] [QuasiCompact fZ] [IsSeparated fZ]
    (jU : U ⟶ X) [IsOpenImmersion jU] (hU : jU ≫ fX = fU)
    (iZ : Z ⟶ X) [IsClosedImmersion iZ] (hZ : iZ ≫ fX = fZ)
    (hdisj : Disjoint (Set.range jU) (Set.range iZ))
    (hcov : Set.range jU ∪ Set.range iZ = Set.univ)
    (jcX : CompactificationOf (Over.mk fX)) (jcU : CompactificationOf (Over.mk fU))
    (jcZ : CompactificationOf (Over.mk fZ))
    (L : EtaleModules.{u, 0} (ZMod ℓ) X) (j : ℤ)
    (hX : IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fX jcX (ZMod ℓ) j).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L)))
    (hZ' : IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fZ jcZ (ZMod ℓ) (j - 1)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L)))) :
    IsZero ((compactlySupportedCohomologyGroup.{u, 0} k fU jcU (ZMod ℓ) j).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleRestriction.{u, 0} (ZMod ℓ) jU).obj L))) := by
  have hij : Set.range jU.base = (Set.range iZ.base)ᶜ := by
    ext x
    simp only [Set.mem_compl_iff]
    constructor
    · intro hx hx'
      exact Set.disjoint_left.1 hdisj hx hx'
    · intro hx
      have : x ∈ Set.range jU ∪ Set.range iZ := hcov ▸ Set.mem_univ x
      exact this.resolve_right hx
  have h := ChowlaDraft.isZero_Hc_open_of_isZero_Hc_closed' k ℓ fX fU fZ jU hU iZ hZ hij jcX jcU jcZ
    L j hX hZ'
  exact IsZero.of_iso h
    ((compactlySupportedCohomologyGroup.{u, 0} k fU jcU (ZMod ℓ) j).mapIso
      ((DerivedCategory.Plus.singleFunctor _ 0).mapIso
        ((etaleModuleInverseImageRestrictionIso.{u, 0} (ZMod ℓ) jU).app L).symm))

/-- The geometry and sheaves for `m` even, `2 ≤ t < m`
(LEAD: `t = 1` excluded — then `B` lives in `ℙ⁰` and has no Kummer sheaf; see
`monicEven_one_exists_excisionData`).
`A' = monicEvenArr` (the complement in `ℙ^t` of the `m` hyperplanes `ℓ_α = 0`), `B = vandermondeArrangement`
(in `ℙ^{t-1}`), `G = fibrePoly (rootsNorm αs t) 1`, `U_G = Spec k[x][1/G]` the monic interval.
* `jU : U_G ⟶ A'.U` is the open immersion of the chart `x₀ ≠ 0` (`exists_iso_principalOpen`-type chart
  of the open `D₊(x₀)∩ A'.U`, with `G = ∏ℓ_α(1,x)`), over `k`;
* `iZ : B.U ⟶ A'.U` is the closed immersion `A'.U ∩ {x₀ = 0} ≅ B.U` (restricting the forms `ℓ_α` to
  `x₀ = 0` gives `∑_{j<t} α^j x_{j+1}`, the Vandermonde forms), over `k`, with range the complement
  of the range of `jU`;
* `L'` is the Kummer sheaf of `A'` for the unit `g' = ∏ℓ_α / ℓ_1^m` (`isKummerSheaf_of_oddAlong`:
  multiplicity `1` along each `H_α`; `m` even);
* `L'|_{B.U}` is a Kummer sheaf of `B` (`g'|_{B.U}` is `∏ ℓ_α/ℓ_1^m` of the Vandermonde forms);
* `L'|_{U_G} ≅ L_G` since `g'|_{U_G} = G · (x₀/ℓ_1)^m` and `m` is even
  (`nonempty_inverseImage_kummerSheaf_iso`, units differing by a square give isomorphic Kummer sheaves). -/
theorem monicEven_exists_excisionData [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t) (ht2 : 2 ≤ t)
    (htd : t ≤ Multiset.card αs) (htm : t < Multiset.card αs) (heven : Even (Multiset.card αs)) :
    ∃ (jU : Kummer.U k (fibrePoly (rootsNorm αs t) 1) ⟶ (monicEvenArr αs hnd htm heven).U)
      (iZ : (vandermondeArrangement hnd ht htd heven).U ⟶ (monicEvenArr αs hnd htm heven).U)
      (_ : IsOpenImmersion jU) (_ : IsClosedImmersion iZ)
      (L' : EtaleModules.{u, 0} (ZMod ℓ) (monicEvenArr αs hnd htm heven).U),
      jU ≫ (monicEvenArr αs hnd htm heven).toSpec =
        Kummer.toSpec (fibrePoly (rootsNorm αs t) 1) ∧
      iZ ≫ (monicEvenArr αs hnd htm heven).toSpec = (vandermondeArrangement hnd ht htd heven).toSpec ∧
      Disjoint (Set.range jU) (Set.range iZ) ∧ Set.range jU ∪ Set.range iZ = Set.univ ∧
      (monicEvenArr αs hnd htm heven).IsKummerSheaf ℓ L' ∧
      (vandermondeArrangement hnd ht htd heven).IsKummerSheaf ℓ
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L') ∧
      Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) jU).obj L' ≅
        Kummer.kummerSheaf k ℓ (fibrePoly (rootsNorm αs t) 1) hk) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  set A := monicEvenArr αs hnd htm heven with hAdef
  set B := vandermondeArrangement hnd ht htd heven with hBdef
  have hcard : Multiset.card αs - 1 + 1 = Multiset.card αs := by omega
  obtain ⟨m, hm⟩ := heven
  have hr : Even (Multiset.card αs - 1 + 1) := ⟨m, by omega⟩
  have hAB : ∀ i j, A.form i j.succ = (B : GenPosArrangement k s _).form i j := by
    intro i j
    simp [hAdef, hBdef, monicEvenArr, vandermondeArrangement, monicRow]
  have hG : A.affineProdAll = fibrePoly (rootsNorm αs (s + 1)) 1 := by
    rw [← prod_monicRow_affine]
    refine Fintype.prod_equiv (finCongr hcard) _ _ (fun i => ?_)
    simp [GenPosArrangement.affineForm, hAdef, monicEvenArr]
  obtain ⟨jU, hjU, u, h1, h2, h3⟩ := A.exists_chart_openImmersion (m := m) (by omega)
  obtain ⟨iZ, hiZ, h4, h5, h6⟩ := GenPosArrangement.exists_closedImmersion_complement A
    (B : GenPosArrangement k s _) hAB
  obtain ⟨L, hcov, hKA, ⟨e⟩⟩ := GenPosArrangement.exists_kummerSheaf_of_chart (ℓ := ℓ) A hℓ2 hk
    (by omega) hr (m := m) (by omega) jU u h3
  have hKB := GenPosArrangement.isKummerSheaf_inverseImage (ℓ := ℓ) A (B : GenPosArrangement k s _)
    hk (by omega) hr iZ h6 L hcov
  have main : ∃ (jU : Kummer.U k A.affineProdAll ⟶ A.U)
      (iZ : (B : GenPosArrangement k s _).U ⟶ A.U)
      (_ : IsOpenImmersion jU) (_ : IsClosedImmersion iZ)
      (L' : EtaleModules.{u, 0} (ZMod ℓ) A.U),
      jU ≫ A.toSpec = Kummer.toSpec A.affineProdAll ∧
      iZ ≫ A.toSpec = (B : GenPosArrangement k s _).toSpec ∧
      Disjoint (Set.range jU) (Set.range iZ) ∧ Set.range jU ∪ Set.range iZ = Set.univ ∧
      A.IsKummerSheaf ℓ L' ∧
      (B : GenPosArrangement k s _).IsKummerSheaf ℓ
        ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L') ∧
      Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) jU).obj L' ≅
        Kummer.kummerSheaf k ℓ A.affineProdAll hk) := by
    refine ⟨jU, iZ, hjU, hiZ, L, h1, h4, ?_, ?_, hKA, hKB, ⟨e⟩⟩
    · rw [h2, h5]; exact disjoint_compl_right
    · rw [h2, h5]; exact Set.union_compl_self _
  rw [hG] at main
  exact main

/-- Excision for `m` even, `1 ≤ t < m`: assembled from `monicEven_exists_excisionData` and
`isZero_Hc_open_of_isZero_Hc_closed`. -/
theorem monicEven_exists_excision [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t) (ht2 : 2 ≤ t)
    (htd : t ≤ Multiset.card αs) (htm : t < Multiset.card αs) (heven : Even (Multiset.card αs)) :
    ∃ (L' : EtaleModules.{u, 0} (ZMod ℓ) (monicEvenArr αs hnd htm heven).U)
      (LB : EtaleModules.{u, 0} (ZMod ℓ) (vandermondeArrangement hnd ht htd heven).U),
      (monicEvenArr αs hnd htm heven).IsKummerSheaf ℓ L' ∧
      (vandermondeArrangement hnd ht htd heven).IsKummerSheaf ℓ LB ∧
      ∀ (jc : CompactificationOf (Over.mk (monicEvenArr αs hnd htm heven).toSpec))
        (jcB : CompactificationOf (Over.mk (vandermondeArrangement hnd ht htd heven).toSpec))
        (j : ℤ),
        IsZero ((monicEvenArr αs hnd htm heven).compactCohomology ℓ L' jc j) →
        IsZero ((vandermondeArrangement hnd ht htd heven).compactCohomology ℓ LB jcB (j - 1)) →
        Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk j) := by
  obtain ⟨jU, iZ, hjU, hiZ, L', hU, hZ, hdisj, hcov, hL', hLB, ⟨eU⟩⟩ :=
    monicEven_exists_excisionData (ℓ := ℓ) hℓ2 hk hnd ht ht2 htd htm heven
  refine ⟨L', _, hL', hLB, fun jc jcB j h1 h2 => ?_⟩
  have := isZero_Hc_open_of_isZero_Hc_closed k ℓ _ _ _ jU hU iZ hZ hdisj hcov jc
    (Kummer.compactification k _) jcB L' j h1 h2
  refine ModuleCat.isZero_iff_subsingleton.1 (IsZero.of_iso this ?_)
  exact (compactlySupportedCohomologyGroup.{u, 0} k _ _ (ZMod ℓ) j).mapIso
    ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eU).symm

/-- An arrangement in `ℙ⁰` all of whose forms are `1` has `U ≅ Spec k`. -/
theorem isIso_toSpec_of_zero {r : ℕ} (B : GenPosArrangement k 0 r)
    (hone : ∀ i j, B.form i j = 1) : IsIso B.toSpec := by
  have hB : B.form 0 = Pi.single 0 1 := by
    funext j
    have : j = 0 := Fin.eq_zero j
    subst this
    simp [hone]
  obtain ⟨e, he, -⟩ := exists_iso_principalOpen_inv_eq_projMap B hB (Nat.zero_le _)
  have hG : B.affineProd = 1 := by
    simp [GenPosArrangement.affineProd, GenPosArrangement.affineForm, hone]
  have : IsIso (Kummer.toSpec (k := k) B.affineProd) := by
    rw [hG]; exact ChowlaDraft.Kummer.isIso_toSpec_one k
  rw [← he]
  haveI : IsIso (specStructureMap k (PrincipalOpenRing k 0 B.affineProd)) := this
  infer_instance

/-- **The point at infinity.**  If the forms of `A` (in `ℙ¹`) restrict to the constant forms `1` of
`B` (in `ℙ⁰`), there is a closed immersion `Spec k ⟶ A.U` over `k` (the point `[0 : 1]`) onto the
complement of the chart `{x₀ ≠ 0}`. -/
theorem exists_point_complement {r : ℕ} (A : GenPosArrangement k 1 r) (B : GenPosArrangement k 0 r)
    (hAB : ∀ i j, A.form i j.succ = B.form i j) (hone : ∀ i j, B.form i j = 1) :
    ∃ (iZ : Spec (.of k) ⟶ A.U) (_ : IsClosedImmersion iZ),
      iZ ≫ A.toSpec = 𝟙 _ ∧ Set.range iZ = (A.chartOpen : Set A.U)ᶜ := by
  obtain ⟨i', hi', h1, h2, -⟩ := GenPosArrangement.exists_closedImmersion_complement A B hAB
  haveI := isIso_toSpec_of_zero B hone
  refine ⟨inv B.toSpec ≫ i', inferInstance, by simp [h1], ?_⟩
  rw [← h2, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (Scheme.Hom.surjective (inv B.toSpec)).range_eq, Set.image_univ]

/-- The geometry and sheaves for `m` even, `t = 1 < m`: as in
`monicEven_exists_excisionData`, but the closed complement `A'.U ∩ {x₀ = 0}` of the chart is the single
point `[0 : 1]` of `ℙ¹` (no form `ℓ_α` vanishes there: `ℓ_α(0, 1) = 1`), i.e. `iZ : Spec k ⟶ A'.U`. -/
theorem monicEven_one_exists_excisionData [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2)
    {αs : Multiset k} (hnd : αs.Nodup) (htm : 1 < Multiset.card αs)
    (heven : Even (Multiset.card αs)) :
    ∃ (jU : Kummer.U k (fibrePoly (rootsNorm αs 1) 1) ⟶ (monicEvenArr αs hnd htm heven).U)
      (iZ : Spec (.of k) ⟶ (monicEvenArr αs hnd htm heven).U)
      (_ : IsOpenImmersion jU) (_ : IsClosedImmersion iZ)
      (L' : EtaleModules.{u, 0} (ZMod ℓ) (monicEvenArr αs hnd htm heven).U),
      jU ≫ (monicEvenArr αs hnd htm heven).toSpec =
        Kummer.toSpec (fibrePoly (rootsNorm αs 1) 1) ∧
      iZ ≫ (monicEvenArr αs hnd htm heven).toSpec = 𝟙 _ ∧
      Disjoint (Set.range jU) (Set.range iZ) ∧ Set.range jU ∪ Set.range iZ = Set.univ ∧
      (monicEvenArr αs hnd htm heven).IsKummerSheaf ℓ L' ∧
      Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) jU).obj L' ≅
        Kummer.kummerSheaf k ℓ (fibrePoly (rootsNorm αs 1) 1) hk) := by
  set A := monicEvenArr αs hnd htm heven with hAdef
  have htd : 1 ≤ Multiset.card αs := htm.le
  set B := vandermondeArrangement hnd le_rfl htd heven with hBdef
  have hcard : Multiset.card αs - 1 + 1 = Multiset.card αs := by omega
  obtain ⟨m, hm⟩ := heven
  have hr : Even (Multiset.card αs - 1 + 1) := ⟨m, by omega⟩
  have hAB : ∀ i j, A.form i j.succ = (B : GenPosArrangement k 0 _).form i j := by
    intro i j
    simp [hAdef, hBdef, monicEvenArr, vandermondeArrangement, monicRow]
  have hone : ∀ i j, (B : GenPosArrangement k 0 _).form i j = 1 := by
    intro i j
    have : j = 0 := Fin.eq_zero j
    subst this
    simp [hBdef, vandermondeArrangement]
  have hG : A.affineProdAll = fibrePoly (rootsNorm αs 1) 1 := by
    rw [← prod_monicRow_affine]
    refine Fintype.prod_equiv (finCongr hcard) _ _ (fun i => ?_)
    simp [GenPosArrangement.affineForm, hAdef, monicEvenArr]
  obtain ⟨jU, hjU, u, h1, h2, h3⟩ := A.exists_chart_openImmersion (m := m) (by omega)
  obtain ⟨iZ, hiZ, h4, h5⟩ := exists_point_complement A (B : GenPosArrangement k 0 _) hAB hone
  obtain ⟨L, hcov, hKA, ⟨e⟩⟩ := GenPosArrangement.exists_kummerSheaf_of_chart (ℓ := ℓ) A hℓ2 hk
    le_rfl hr (m := m) (by omega) jU u h3
  have main : ∃ (jU : Kummer.U k A.affineProdAll ⟶ A.U)
      (iZ : Spec (.of k) ⟶ A.U)
      (_ : IsOpenImmersion jU) (_ : IsClosedImmersion iZ)
      (L' : EtaleModules.{u, 0} (ZMod ℓ) A.U),
      jU ≫ A.toSpec = Kummer.toSpec A.affineProdAll ∧
      iZ ≫ A.toSpec = 𝟙 _ ∧
      Disjoint (Set.range jU) (Set.range iZ) ∧ Set.range jU ∪ Set.range iZ = Set.univ ∧
      A.IsKummerSheaf ℓ L' ∧
      Nonempty ((etaleModuleRestriction.{u, 0} (ZMod ℓ) jU).obj L' ≅
        Kummer.kummerSheaf k ℓ A.affineProdAll hk) := by
    refine ⟨jU, iZ, hjU, hiZ, L, h1, h4, ?_, ?_, hKA, ⟨e⟩⟩
    · rw [h2, h5]; exact disjoint_compl_right
    · rw [h2, h5]; exact Set.union_compl_self _
  rw [hG] at main
  exact main

/-- **MON-a, `m` even, `t = 1 < m`** (the curve `𝔸¹ ∖ {-α}`): excision of the point at infinity from
`A'.U = ℙ¹ ∖ {m points}`, whose cohomology sits in degree `1`. -/
theorem subsingleton_Hc_monic_of_even_one [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup)
    (htm : 1 < Multiset.card αs) (heven : Even (Multiset.card αs))
    (i : ℤ) (hi : i ≠ 1) :
    Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs 1) 1) hk i) := by
  obtain ⟨jU, iZ, hjU, hiZ, L', hU, hZ, hdisj, hcov, hL', ⟨eU⟩⟩ :=
    monicEven_one_exists_excisionData (ℓ := ℓ) hℓ2 hk hnd htm heven
  obtain ⟨jc⟩ : Nonempty (CompactificationOf (Over.mk (monicEvenArr αs hnd htm heven).toSpec)) :=
    IsCofiltered.nonempty
  obtain ⟨jcZ⟩ : Nonempty (CompactificationOf (Over.mk (𝟙 (Spec (.of k))))) := IsCofiltered.nonempty
  have h1 := GenPosArrangement.isZero_Hc_of_ne hℓ2 hℓK hL' jc i (by exact_mod_cast hi)
  have h2 := isZero_compactCohomology_of_isIso (ℓ := ℓ) (𝟙 (Spec (.of k))) jcZ
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) iZ).obj L') (i - 1) (by omega)
  have := isZero_Hc_open_of_isZero_Hc_closed k ℓ _ _ _ jU hU iZ hZ hdisj hcov jc
    (Kummer.compactification k _) jcZ L' i h1 h2
  refine ModuleCat.isZero_iff_subsingleton.1 (IsZero.of_iso this ?_)
  exact (compactlySupportedCohomologyGroup.{u, 0} k _ _ (ZMod ℓ) i).mapIso
    ((DerivedCategory.Plus.singleFunctor _ 0).mapIso eU).symm

/-- **MON-a, `m` even, `2 ≤ t < m`.** -/
theorem subsingleton_Hc_monic_of_even_lt [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : k))
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t) (ht2 : 2 ≤ t)
    (htd : t ≤ Multiset.card αs) (htm : t < Multiset.card αs) (heven : Even (Multiset.card αs))
    (i : ℤ) (hi : i ≠ t) :
    Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i) := by
  obtain ⟨L', LB, hL', hLB, h⟩ := monicEven_exists_excision (ℓ := ℓ) hℓ2 hk hnd ht ht2 htd htm heven
  obtain ⟨jc⟩ : Nonempty (CompactificationOf (Over.mk (monicEvenArr αs hnd htm heven).toSpec)) :=
    IsCofiltered.nonempty
  obtain ⟨jcB⟩ : Nonempty (CompactificationOf
      (Over.mk (vandermondeArrangement hnd ht htd heven).toSpec)) := IsCofiltered.nonempty
  refine h jc jcB i (GenPosArrangement.isZero_Hc_of_ne hℓ2 hℓK hL' jc i hi)
    (GenPosArrangement.isZero_Hc_of_ne hℓ2 hℓK hLB jcB (i - 1) ?_)
  have : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  omega

/-- The affine change of variables `X i ↦ ∑ j, M i j X j + a i` (inverse matrix `N`). -/
noncomputable def affineSubstEquiv {n : ℕ} (M N : Matrix (Fin n) (Fin n) k) (hMN : M * N = 1)
    (hNM : N * M = 1) (a : Fin n → k) :
    MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k :=
  AlgEquiv.ofAlgHom
    (aeval fun i => ∑ j, C (M i j) * X j + C (a i))
    (aeval fun j => ∑ l, C (N j l) * (X l - C (a l)))
    (by
      ext j : 1
      simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, map_sub, AlgHom.id_apply, aeval_C,
        algebraMap_eq, map_add]
      have : ∀ l, C (N j l) * (∑ p, C (M l p) * X p + C (a l) - C (a l)) =
          ∑ p, C (N j l * M l p) * X p := fun l => by
        rw [add_sub_cancel_right, Finset.mul_sum]; simp [C_mul, mul_assoc]
      simp only [this]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hNM, Matrix.one_apply]
      simp)
    (by
      ext i : 1
      simp only [AlgHom.comp_apply, aeval_X, map_sum, map_mul, map_sub, AlgHom.id_apply, aeval_C,
        algebraMap_eq, map_add]
      have : ∀ j, C (M i j) * ∑ l, C (N j l) * (X l - C (a l)) =
          ∑ l, C (M i j * N j l) * X l - ∑ l, C (M i j * N j l) * C (a l) := fun j => by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [C_mul]; ring
      simp only [this, Finset.sum_sub_distrib]
      rw [Finset.sum_comm, Finset.sum_comm (f := fun j l => C (M i j * N j l) * C (a l))]
      simp only [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hMN, Matrix.one_apply]
      simp)

/-- Formula for the affine substitution automorphism `affineSubstEquiv` on a variable: `X i ↦ ∑ j, M i j * X j + a i`. -/
theorem affineSubstEquiv_X {n : ℕ} (M N : Matrix (Fin n) (Fin n) k) (hMN : M * N = 1)
    (hNM : N * M = 1) (a : Fin n → k) (i : Fin n) :
    affineSubstEquiv M N hMN hNM a (X i) = ∑ j, C (M i j) * X j + C (a i) := by
  simp [affineSubstEquiv]

/-- Vanishing of compactly supported cohomology of the Kummer sheaf of the product `X₀ ⋯ X_{n-1}` on the torus-type locus of `𝔸ⁿ` over an algebraically closed field (`n ≥ 1`, `ℓ`, `char k` odd): every `H^i_c` is trivial. Proved by a Künneth-type reduction on one coordinate. -/
theorem subsingleton_Hc_prod_X [IsAlgClosed k] (hℓ2 : ℓ ≠ 2) (hk : ringChar k ≠ 2) {n : ℕ}
    (hn : 1 ≤ n) (i : ℤ) :
    Subsingleton (Kummer.Hc k ℓ (∏ j : Fin n, (X j : MvPolynomial (Fin n) k)) hk i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : (∏ j : Fin (n + 1), (X j : MvPolynomial (Fin (n + 1)) k)) =
      X 0 * liftSucc (∏ j : Fin n, (X j : MvPolynomial (Fin n) k)) := by
    rw [Fin.prod_univ_succ]
    show _ = X 0 * MvPolynomial.rename Fin.succ _
    rw [map_prod]
    simp
  rw [this]
  exact subsingleton_Hc_X_mul hℓ2 hk _ i

/-- **MON-a, `m` even, `t = m`** (`U ≅ 𝔾_m^m` via `h ↦ (h(α) + α^t)_α`, Vandermonde):
`H^i_c(U, L_G) = 0` in all degrees. -/
theorem subsingleton_Hc_monic_of_even_eq [IsAlgClosed k] (hℓ2 : ℓ ≠ 2)
    (hk : ringChar k ≠ 2) {αs : Multiset k} (hnd : αs.Nodup) {t : ℕ} (ht : 1 ≤ t)
    (htm : t = Multiset.card αs) (heven : Even (Multiset.card αs)) (i : ℤ) :
    Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs t) 1) hk i) := by
  subst htm
  set m := Multiset.card αs
  let V : Matrix (Fin m) (Fin m) k := Matrix.vandermonde (fun i => vdPt αs i)
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro x y hxy
    exact Fin.ext (vdPt_injOn αs hnd x.2 y.2 hxy)
  have hu : IsUnit V.det := hdet.isUnit
  have h1 : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ hu
  let φ := affineSubstEquiv V V⁻¹ h1 h2 (fun i => vdPt αs i ^ m)
  have hφ : φ (∏ j : Fin m, (X j : MvPolynomial (Fin m) k)) =
      fibrePoly (rootsNorm αs m) 1 := by
    rw [← prod_monicRow_affine, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [affineSubstEquiv_X]
    simp [V, monicRow, add_comm]
  obtain ⟨e⟩ := Kummer.Hc_nonempty_iso_of_aut ℓ (∏ j : Fin m, (X j : MvPolynomial (Fin m) k)) hk φ i
  rw [hφ] at e
  haveI := subsingleton_Hc_prod_X (k := k) (ℓ := ℓ) hℓ2 hk (n := m) ht i
  exact e.symm.toLinearEquiv.toEquiv.subsingleton

/-- **MON-a, `t = 0`**: `U = Spec k`, `L = Λ`, `H^i_c = 0` for `i ≠ 0`. -/
theorem subsingleton_Hc_monic_zero [IsAlgClosed k] (hk : ringChar k ≠ 2) {αs : Multiset k}
    (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (Kummer.Hc k ℓ (fibrePoly (rootsNorm αs 0) 1) hk i) := by
  rw [fibrePoly_rootsNorm_zero]
  have h := Kummer.finrank_Hc_one_le ℓ hk i
  rw [if_neg hi] at h
  haveI : Module.Finite (ZMod ℓ) (Kummer.Hc k ℓ (1 : MvPolynomial (Fin 0) k) hk i) :=
    Kummer.finite_Hc _ _ _ _
  exact Module.finrank_zero_iff.1 (Nat.le_zero.1 h)

end LocalModel
end ChowlaDraft
