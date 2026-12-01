module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbertDivisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.CartierLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.CartierKPoint
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.Connect
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.NoetherianOpens
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.FibreChi
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.SmoothStrat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbChart
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.AlgebraicGeometry.PicardGroup.TensorPower
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.CohomologyClassDivisor

set_option maxSynthPendingDepth 3

/-!
# G3/S5: finite-type chart, finitely many components, divisor classes modulo `algTriv`

Assembly of the Hilbert-scheme route: a finite type `K`-scheme `W` with a flat closed subscheme
`Z ⊆ S ×_K W` hitting every effective Cartier divisor with Hilbert polynomial `P` (input
`exists_hilbChart`, from S2/S3b: a quasi-compact étale chart of `Hilb^P`), the Cartier locus
(S4), its finitely many irreducible components, and the connecting lemma (`Connect.lean`).
The final statement is `keyStatement`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Divisors Opposite

universe u

namespace KLOS.Descent.Lnt.G3

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

/-- The key statement of S5 (as consumed by S6). `h` is the class of `H`. -/
def KeyStatement (hdim : topologicalKrullDim X = 2) (h : Pic X) : Prop :=
  ∃ C : Set (Pic X), C.Finite ∧ ∃ m : ℕ, 0 < m ∧ ∀ x ∈ numTrivSubgroup f hdim,
    ∃ c ∈ C, x + m • h - c ∈ algTrivSubgroup f

/-- `KeyStatement` with the smaller group `algTrivSmSubgroup` (smooth generators). -/
def KeyStatementSm (hdim : topologicalKrullDim X = 2) (h : Pic X) : Prop :=
  ∃ C : Set (Pic X), C.Finite ∧ ∃ m : ℕ, 0 < m ∧ ∀ x ∈ numTrivSubgroup f hdim,
    ∃ c ∈ C, x + m • h - c ∈ algTrivSmSubgroup f

theorem KeyStatementSm.keyStatement {hdim : topologicalKrullDim X = 2} {h : Pic X}
    (H : KeyStatementSm f hdim h) : KeyStatement f hdim h := by
  obtain ⟨C, hC, m, hm, H⟩ := H
  exact ⟨C, hC, m, hm, fun x hx => by
    obtain ⟨c, hc, h⟩ := H x hx
    exact ⟨c, hc, algTrivSmSubgroup_le f h⟩⟩

section Chart

variable [IsIntegral X] [IsNoetherian X] (H : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]

/-- **Input (S2 + S3b + S4 chart).** There is a finite type `K`-scheme `W` and a closed
subscheme `Z ⊆ X ×_K W`, flat and of finite presentation over `W`, such that every effective
Cartier divisor `D` of `X` with `χ(D, H^n|_D) = P(n)` for all `n` is the fibre `Z_w` of a
`K`-point `w` of `W`. (From `Hilb^P` being an algebraic space of finite presentation over `K`
with a surjective étale scheme chart, taken quasi-compact; `K`-points lift as `K = K̄`.) -/
theorem exists_hilbChart [IsAlgClosed k] (hdim : topologicalKrullDim X ≤ 2) (hH : Scheme.Modules.IsAmple X H) (P : Polynomial ℚ) :
    ∃ (W : Scheme.{u}) (g : W ⟶ Spec (.of k)) (_ : LocallyOfFiniteType g) (_ : IsNoetherian W)
      (Z : (pullback f g).IdealSheafData)
      (_ : Flat (Z.subschemeι ≫ pullback.snd f g))
      (_ : LocallyOfFinitePresentation (Z.subschemeι ≫ pullback.snd f g)),
      ∀ D : X.IdealSheafData, IsEffectiveCartierDivisor D →
        (∀ n : ℤ, (chiRestrict (k := k) f D (HodgeRR.tpow H n) : ℚ) = P.eval (n : ℚ)) →
        ∃ (w : Spec (.of k) ⟶ W) (hw : w ≫ g = 𝟙 _), Z.comap (kpointInclusion f g w hw) = D :=
  exists_hilbChart_of_isAmple f H hdim hH P

end Chart

section Components

variable {k : Type u} [Field k] {W : Scheme.{u}} (g : W ⟶ Spec (.of k)) [LocallyOfFiniteType g]
  [IsNoetherian W]

/-- **Input (noetherian stratification).** In characteristic `0` (so `K` is perfect), a finite type
`K`-scheme is, on `K`-points, covered by finitely many locally closed integral subschemes which are
smooth over `K` (the smooth locus of a reduced scheme is open dense; recurse on the complement). -/
theorem exists_smooth_stratification [IsAlgClosed k] [CharZero k] :
    ∃ (n : ℕ) (V : Fin n → Scheme.{u}) (_ : ∀ i, IsIntegral (V i))
      (j : ∀ i, V i ⟶ W) (_ : ∀ i, IsImmersion (j i))
      (gV : ∀ i, V i ⟶ Spec (.of k)) (_ : ∀ i, j i ≫ g = gV i)
      (_ : ∀ i, Smooth (gV i)),
      ∀ (w : Spec (.of k) ⟶ W), w ≫ g = 𝟙 _ → ∃ i, ∃ w' : Spec (.of k) ⟶ V i, w' ≫ j i = w :=
  SmoothStrat.main g

/-- A morphism from a reduced scheme whose image lies in the support of `I` factors through
`I.subscheme`. -/
theorem exists_lift_subscheme {W X' : Scheme.{u}} (I : W.IdealSheafData) [IsReduced X']
    (w : X' ⟶ W) (h : Set.range w ⊆ I.support) : ∃ s : X' ⟶ I.subscheme, s ≫ I.subschemeι = w := by
  have hs : Surjective (pullback.fst w I.subschemeι) := by
    rw [surjective_iff, ← Set.range_eq_univ, Scheme.Pullback.range_fst]
    refine Set.eq_univ_of_forall fun x => ?_
    rw [Set.mem_preimage, Scheme.IdealSheafData.range_subschemeι]
    exact h ⟨x, rfl⟩
  haveI := isIso_of_isClosedImmersion_of_surjective (pullback.fst w I.subschemeι)
  refine ⟨inv (pullback.fst w I.subschemeι) ≫ pullback.snd _ _, ?_⟩
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

/-- A noetherian finite type `K`-scheme is covered, on `K`-points, by finitely many integral
finite type closed subschemes (reduced structures on the irreducible components). -/
theorem exists_integral_cover :
    ∃ (n : ℕ) (V : Fin n → Scheme.{u}) (_ : ∀ i, IsIntegral (V i))
      (j : ∀ i, V i ⟶ W) (_ : ∀ i, IsClosedImmersion (j i))
      (gV : ∀ i, V i ⟶ Spec (.of k)) (_ : ∀ i, j i ≫ g = gV i)
      (_ : ∀ i, LocallyOfFiniteType (gV i)),
      ∀ (w : Spec (.of k) ⟶ W), w ≫ g = 𝟙 _ → ∃ i, ∃ w' : Spec (.of k) ⟶ V i, w' ≫ j i = w := by
  classical
  have hfin : (irreducibleComponents W).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  haveI : Fintype (irreducibleComponents W) := hfin.fintype
  let e := (Fintype.equivFin (irreducibleComponents W)).symm
  let I : Fin (Fintype.card (irreducibleComponents W)) → W.IdealSheafData := fun i =>
    Scheme.IdealSheafData.vanishingIdeal
      ⟨(e i).1, isClosed_of_mem_irreducibleComponents _ (e i).2⟩
  have hred : ∀ i, IsReduced (I i).subscheme := fun i =>
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have hirr : ∀ i, IrreducibleSpace (I i).subscheme := fun i =>
    Scheme.IdealSheafData.irreducibleSpace_subscheme W (I i) (by
      rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
      exact (e i).2.1)
  have hint : ∀ i, IsIntegral (I i).subscheme := fun i =>
    isIntegral_of_irreducibleSpace_of_isReduced _
  refine ⟨_, fun i => (I i).subscheme, hint, fun i => (I i).subschemeι, fun i => inferInstance,
    fun i => (I i).subschemeι ≫ g, fun i => rfl, fun i => inferInstance, ?_⟩
  intro w hw
  let p := w.base default
  let Zp := irreducibleComponent p
  have hZp : Zp ∈ irreducibleComponents W := irreducibleComponent_mem_irreducibleComponents p
  let i := e.symm ⟨Zp, hZp⟩
  refine ⟨i, ?_⟩
  apply exists_lift_subscheme
  rintro _ ⟨x, rfl⟩
  have hx : x = default := Subsingleton.elim _ _
  subst hx
  show p ∈ ((I i).support : Set W)
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have : (e i : Set W) = Zp := by simp [i]
  show p ∈ (e i : Set W)
  rw [this]
  exact mem_irreducibleComponent

end Components

theorem pullbackPicardHom_eq_schemePullbackClass {X Y : Scheme.{u}} (φ : X ⟶ Y) (x : Pic Y) :
    Stacks.SheafOfModules.pullbackPicardHom φ x = Stacks.Picard.schemePullbackClass φ x := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf x
  exact (Stacks.SheafOfModules.pullbackPicardHom_picardClass φ _ hL).trans
    (Stacks.Picard.pullbackClass_classOf φ.toLRSHom.toShHom L hL).symm

section FamilyClass

variable {k : Type u} [Field k] {X W : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : W ⟶ Spec (.of k))
  [Flat f] [LocallyOfFinitePresentation f] [UniversallyClosed f]
  (Z : (pullback f g).IdealSheafData)
  [Flat (Z.subschemeι ≫ pullback.snd f g)]
  [LocallyOfFinitePresentation (Z.subschemeι ≫ pullback.snd f g)]

/-- Over a finite type piece `V` of the Cartier locus, the divisors `Z_w` form a family with an
invertible sheaf on `X ×_K V` restricting to `O(Z_w)` at each `K`-point. -/
theorem exists_family_class {V : Scheme.{u}} (j : V ⟶ W) (gV : V ⟶ Spec (.of k))
    (hj : j ≫ g = gV) (hr : Set.range j ⊆ cartierLocus (pullback.snd f g) Z) :
    ∃ L : Pic (pullback f gV), ∀ (v : Spec (.of k) ⟶ V) (hv : v ≫ gV = 𝟙 _),
      ∃ h : IsEffectiveCartierDivisor
          (Z.comap (kpointInclusion f g (v ≫ j) (by rw [Category.assoc, hj, hv]))),
        @picardClass _ _ h = fibreClass f gV L v hv := by
  let U₀ : W.Opens := ⟨cartierLocus (pullback.snd f g) Z, isOpen_cartierLocus (pullback.snd f g) Z⟩
  let Y₀ := cartierPreimage f g Z
  haveI hC : IsEffectiveCartierDivisor (Z.comap Y₀.ι) :=
    (isRelativeEffectiveCartierDivisor_preimage_cartierLocus (pullback.snd f g) Z).1
  let r : pullback f gV ⟶ pullback f g :=
    pullback.map f gV f g (𝟙 X) j (𝟙 _) (by simp) (by simp [hj])
  have hrsnd : r ≫ pullback.snd f g = pullback.snd f gV ≫ j := by simp [r]
  have hrfst : r ≫ pullback.fst f g = pullback.fst f gV := by simp [r]
  have hrsnd' : r ≫ pullback.snd f g = pullback.snd f gV ≫ j := hrsnd
  have hrange : Set.range r ⊆ Set.range Y₀.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    show (pullback.snd f g) (r y) ∈ U₀
    have : (pullback.snd f g) (r y) = j ((pullback.snd f gV) y) := by
      rw [← Scheme.Hom.comp_apply, hrsnd, Scheme.Hom.comp_apply]
    rw [this]
    exact hr ⟨_, rfl⟩
  let q : pullback f gV ⟶ Y₀.toScheme := IsOpenImmersion.lift Y₀.ι r hrange
  have hq : q ≫ Y₀.ι = r := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Stacks.SheafOfModules.pullbackPicardHom q (picardClass (Z.comap Y₀.ι)), ?_⟩
  intro v hv
  have hw : (v ≫ j) ≫ g = 𝟙 _ := by rw [Category.assoc, hj, hv]
  have ht : (v ≫ j) default ∈ cartierLocus (pullback.snd f g) Z := hr ⟨v default, rfl⟩
  have h' := isEffectiveCartierDivisor_comap_kpointInclusion f g (v ≫ j) hw Z default ht
  have hcls := picardClass_kpoint f g (v ≫ j) hw Z default ht
  refine ⟨h', ?_⟩
  have hfq : fibreInc f gV v hv ≫ q = kpointLift f g (v ≫ j) hw Z default ht := by
    rw [← cancel_mono Y₀.ι]
    rw [kpointLift_ι, Category.assoc, hq]
    change _ = fibreInc f g (v ≫ j) hw
    apply pullback.hom_ext
    · rw [Category.assoc, hrfst, fibreInc_fst, fibreInc_fst]
    · rw [Category.assoc, hrsnd', ← Category.assoc, fibreInc_snd, fibreInc_snd, Category.assoc]
  rw [fibreClass, ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply, hfq,
    pullbackPicardHom_eq_schemePullbackClass]
  exact hcls.symm

end FamilyClass



theorem isEffectiveCartierDivisor_zeroScheme_of_regular (L : X.Modules)
    [h : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : L.sections)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    IsEffectiveCartierDivisor (AlgebraicGeometry.zeroScheme X L (s.eval (op ⊤))) := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := h
  exact (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X L s).2 hs

section Main

variable [IsAlgClosed k] [IsIntegral X] [IsNoetherian X] (hreg : IsRegular X)
  (hdim : topologicalKrullDim X = 2) (H : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H] (hH : Scheme.Modules.IsAmple X H)

theorem picardClass_tpow (m : ℕ) :
    Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf (HodgeRR.tpow H m) inferInstance =
      m • Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf H inferInstance := by
  have := Stacks.SheafOfModules.picardClass_schemeTensorPower X H inferInstance (m : ℤ)
  rw [natCast_zsmul] at this
  exact this

include hreg hH in
/-- **Key statement (S5), smooth version.** -/
theorem keyStatement_sm [CharZero k] :
    KeyStatementSm f hdim
      (Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf H inferInstance) := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_effective_divisor_fixed_hilbert f hreg hdim H hH
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = m₀ + 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ := hm₀ m (by omega)
  obtain ⟨W, g, _, _, Z, _, _, hchart⟩ := exists_hilbChart f H hdim.le hH P
  let U₀ : W.Opens := ⟨cartierLocus (pullback.snd f g) Z, isOpen_cartierLocus (pullback.snd f g) Z⟩
  haveI : IsNoetherian U₀.toScheme := isNoetherian_opens U₀
  obtain ⟨n, V, hV, j, himm, gV, hjg, hsm, hcover⟩ := exists_smooth_stratification (U₀.ι ≫ g)
  have hrange : ∀ i, Set.range (j i ≫ U₀.ι) ⊆ cartierLocus (pullback.snd f g) Z := by
    intro i
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hfam := fun i => exists_family_class f g Z (j i ≫ U₀.ι) (gV i)
    (by rw [Category.assoc, hjg]) (hrange i)
  choose L hL using hfam
  have hbase : ∀ i, ∃ c : Pic X, ∀ (v : Spec (.of k) ⟶ V i) (hv : v ≫ gV i = 𝟙 _),
      fibreClass f (gV i) (L i) v hv - c ∈ algTrivSmSubgroup f := by
    intro i
    haveI := hV i
    haveI : LocallyOfFiniteType (gV i) := inferInstance
    by_cases hex : ∃ v : Spec (.of k) ⟶ V i, v ≫ gV i = 𝟙 _
    · obtain ⟨v₀, hv₀⟩ := hex
      exact ⟨fibreClass f (gV i) (L i) v₀ hv₀, fun v hv =>
        fibre_sub_mem_algTrivSm f (gV i) (L i) v₀ v hv₀ hv⟩
    · exact ⟨0, fun v hv => (hex ⟨v, hv⟩).elim⟩
  choose c hc using hbase
  refine ⟨Set.range c, Set.finite_range c, m, by omega, ?_⟩
  intro x hx
  obtain ⟨Lx, hLx, rfl⟩ : ∃ (L : X.Modules)
      (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L),
      Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf L hL = x :=
    Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf x
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Lx := hLx
  obtain ⟨s, hs, hchi⟩ := hP Lx hx
  have hDc : IsEffectiveCartierDivisor
      (AlgebraicGeometry.zeroScheme X (Lx.tensorObj (HodgeRR.tpow H m)) (s.eval (op ⊤))) :=
    isEffectiveCartierDivisor_zeroScheme_of_regular _ s hs
  obtain ⟨w, hw, hZw⟩ := hchart _ hDc hchi
  have ht : w default ∈ cartierLocus (pullback.snd f g) Z :=
    (kpoint_mem_cartierLocus_iff f g w hw Z default).2 (hZw ▸ hDc)
  have hwr : Set.range w ⊆ Set.range U₀.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim y default]
    exact ht
  let wU := IsOpenImmersion.lift U₀.ι w hwr
  have hwU : wU ≫ U₀.ι = w := IsOpenImmersion.lift_fac _ _ _
  have hwUg : wU ≫ (U₀.ι ≫ g) = 𝟙 _ := by rw [← Category.assoc, hwU, hw]
  obtain ⟨i, v, hv⟩ := hcover wU hwUg
  have hvg : v ≫ gV i = 𝟙 _ := by rw [← hjg, ← Category.assoc, hv, hwUg]
  have e : v ≫ (j i ≫ U₀.ι) = w := by rw [← Category.assoc, hv, hwU]
  obtain ⟨h, hcl⟩ := hL i v hvg
  subst e
  have h1 : @picardClass _ _ h = picardClass (AlgebraicGeometry.zeroScheme X (Lx.tensorObj (HodgeRR.tpow H m))
      (s.eval (op ⊤))) := by
    haveI := h
    haveI := hDc
    exact picardClass_congr hZw
  have h2 := AlgebraicGeometry.picardClass_zeroScheme (Lx.tensorObj (HodgeRR.tpow H m))
    inferInstance (s.eval (op ⊤))
  refine ⟨c i, ⟨i, rfl⟩, ?_⟩
  have h3 : Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf Lx hLx +
      m • Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf H inferInstance =
      fibreClass f (gV i) (L i) v hvg := by
    rw [← hcl, h1, h2, picardClass_tensorObj, picardClass_tpow]
  rw [h3]
  exact hc i v hvg

include hreg hH in
/-- **Key statement (S5).** -/
theorem keyStatement [CharZero k] :
    KeyStatement f hdim
      (Stacks.SheafOfModules.picardClass X.presheaf X.ringCatIsSheaf H inferInstance) :=
  (keyStatement_sm f hreg hdim H hH).keyStatement f

end Main

end KLOS.Descent.Lnt.G3

end
