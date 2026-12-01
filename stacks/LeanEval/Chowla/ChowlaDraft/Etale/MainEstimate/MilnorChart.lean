module

public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Family
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.Projective
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.Basic
public import LeanEval.Chowla.ChowlaDraft.ShortInterval.RootEvaluation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# N1-data, d7: the affine chart `𝔸^{t+1} ⊂ ℙ^t_{𝔸²}` restricted to `c₁ = 1`

The ring map `ρ♯ : k[c₁,c₂][h] → k[x₀,…,x_t]`, `c₁ ↦ 1`, `c₂ ↦ x_t`, `h_i ↦ x_i` makes the square
```
𝔸^{t+1} --ρ--> 𝔸^t × 𝔸²
  | pencilMap      | 
 𝔸¹    --σ-->     𝔸²
```
cartesian (`isPullback_chartRho`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace ChowlaDraft
namespace LocalModel
namespace PencilData

variable (k : Type u) [Field k] (αs : Multiset k) (f : Polynomial k) (t : ℕ)

/-- `c₁ ↦ 1, c₂ ↦ x_t` as a ring map `k[c₁,c₂] → k[x₀,…,x_t]`. -/
noncomputable def chartBase : Pencil.BaseRing k →+* MvPolynomial (Fin (t + 1)) k :=
  (MvPolynomial.aeval (R := k) (S₁ := MvPolynomial (Fin (t + 1)) k)
    ![1, MvPolynomial.X (Fin.last t)]).toRingHom

/-- `ρ♯ : k[c₁,c₂][h] → k[x₀,…,x_t]`, `c₁ ↦ 1`, `c₂ ↦ x_t`, `h_i ↦ x_i`. -/
noncomputable def chartRho : Pencil.FibreRing k t →+* MvPolynomial (Fin (t + 1)) k :=
  MvPolynomial.eval₂Hom (chartBase k t) (fun i => MvPolynomial.X i.castSucc)

/-- `c ↦ x_t` as a ring map `k[c] → k[x₀,…,x_t]` (the ring map of `Kummer.pencilMap`). -/
noncomputable def chartLine : Polynomial k →+* MvPolynomial (Fin (t + 1)) k :=
  (Polynomial.aeval (R := k) (MvPolynomial.X (Fin.last t) : MvPolynomial (Fin (t + 1)) k)).toRingHom

/-- `c₁ ↦ 1, c₂ ↦ c` as a ring map `k[c₁,c₂] → k[c]`. -/
noncomputable def chartSigma : Pencil.BaseRing k →+* Polynomial k :=
  (MvPolynomial.aeval (R := k) (S₁ := Polynomial k) ![1, Polynomial.X]).toRingHom

/-- The chart maps `chartLine` and `chartRho` are compatible with the section `chartSigma` and the structure map `BaseRing k → FibreRing k t`. -/
theorem chartLine_comp_sigma :
    (chartLine k t).comp (chartSigma k) = (chartRho k t).comp (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t)) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [chartLine, chartSigma, chartRho, chartBase]
  · fin_cases i <;> simp [chartLine, chartSigma, chartRho, chartBase]

/-- The inverse of `k[c][h] ⊗ ⟶ k[x]`: `x_i ↦ h_i`, `x_t ↦ c`, as a ring map
`k[x₀,…,x_t] → k[h][c]` (`h` over the coefficient ring `k[c]`). -/
noncomputable def chartInv : MvPolynomial (Fin (t + 1)) k →+* MvPolynomial (Fin t) (Polynomial k) :=
  (MvPolynomial.aeval (R := k) (S₁ := MvPolynomial (Fin t) (Polynomial k))
    (Fin.snoc (α := fun _ => MvPolynomial (Fin t) (Polynomial k)) (fun i => MvPolynomial.X i)
      (MvPolynomial.C Polynomial.X))).toRingHom

/-- The ring map `k[c][h] → k[x]` over `chartLine`. -/
noncomputable def chartFwd : MvPolynomial (Fin t) (Polynomial k) →+* MvPolynomial (Fin (t + 1)) k :=
  MvPolynomial.eval₂Hom (chartLine k t) (fun i => MvPolynomial.X i.castSucc)

/-- `chartInv` is a left inverse of `chartLine` on polynomials. -/
theorem chartInv_chartLine (p : Polynomial k) :
    chartInv k t (chartLine k t p) = MvPolynomial.C p := by
  have : (chartInv k t).comp (chartLine k t) = MvPolynomial.C := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [chartLine, chartInv]
    · simp [chartLine, chartInv]
  exact RingHom.congr_fun this p

/-- `chartFwd` followed by `chartInv` is the identity. -/
theorem chartFwd_comp_inv : (chartFwd k t).comp (chartInv k t) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [chartFwd, chartInv, chartLine]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [chartFwd, chartInv, chartLine]
    · simp [chartFwd, chartInv]

/-- `chartInv` followed by `chartFwd` is the identity. -/
theorem chartInv_comp_fwd : (chartInv k t).comp (chartFwd k t) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun p => ?_) (fun i => ?_)
  · simpa [chartFwd] using chartInv_chartLine k t p
  · simp [chartFwd, chartInv]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The ring-theoretic pushout `k[c₁,c₂][h] ⊗_{k[c₁,c₂]} k[c] = k[x₀,…,x_t]`. -/
theorem isPushout_chart :
    IsPushout (CommRingCat.ofHom (chartSigma k))
      (CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t)))
      (CommRingCat.ofHom (chartLine k t)) (CommRingCat.ofHom (chartRho k t)) := by
  letI : Algebra (Pencil.BaseRing k) (Polynomial k) := (chartSigma k).toAlgebra
  letI : Algebra (Polynomial k) (MvPolynomial (Fin (t + 1)) k) := (chartLine k t).toAlgebra
  letI : Algebra (Pencil.FibreRing k t) (MvPolynomial (Fin (t + 1)) k) := (chartRho k t).toAlgebra
  letI : Algebra (Pencil.BaseRing k) (MvPolynomial (Fin (t + 1)) k) :=
    ((chartLine k t).comp (chartSigma k)).toAlgebra
  haveI : IsScalarTower (Pencil.BaseRing k) (Polynomial k) (MvPolynomial (Fin (t + 1)) k) :=
    IsScalarTower.of_algebraMap_eq fun r => rfl
  haveI : IsScalarTower (Pencil.BaseRing k) (Pencil.FibreRing k t) (MvPolynomial (Fin (t + 1)) k) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      show (chartLine k t) (chartSigma k r) = chartRho k t (algebraMap _ _ r)
      exact RingHom.congr_fun (chartLine_comp_sigma k t) r
  let e0 : MvPolynomial (Fin t) (Polynomial k) ≃+* MvPolynomial (Fin (t + 1)) k :=
    RingEquiv.ofRingHom (chartFwd k t) (chartInv k t) (chartFwd_comp_inv k t) (chartInv_comp_fwd k t)
  let e : MvPolynomial (Fin t) (Polynomial k) ≃ₐ[Polynomial k] MvPolynomial (Fin (t + 1)) k :=
    AlgEquiv.ofRingEquiv (f := e0) fun a => by
      show chartFwd k t (MvPolynomial.C a) = chartLine k t a
      simp [chartFwd]
  haveI : Algebra.IsPushout (Pencil.BaseRing k) (Polynomial k) (Pencil.FibreRing k t)
      (MvPolynomial (Fin t) (Polynomial k)) := inferInstance
  haveI : Algebra.IsPushout (Pencil.BaseRing k) (Polynomial k) (Pencil.FibreRing k t)
      (MvPolynomial (Fin (t + 1)) k) :=
    Algebra.IsPushout.of_equiv e (by
      refine RingHom.ext fun x => ?_
      show chartFwd k t (MvPolynomial.map (chartSigma k) x) = chartRho k t x
      have : (chartFwd k t).comp (MvPolynomial.map (chartSigma k)) = chartRho k t := by
        refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
        · have := RingHom.congr_fun (chartLine_comp_sigma k t) r
          simpa [chartFwd, chartRho] using this
        · simp [chartFwd, chartRho]
      exact RingHom.congr_fun this x)
  exact CommRingCat.isPushout_iff_isPushout.mpr this

/-- Evaluation of `k[c₁,c₂]` at `(1, c)`. -/
noncomputable def evalBase (c : k) : Pencil.BaseRing k →+* k :=
  (MvPolynomial.aeval (R := k) (S₁ := k) ![1, c]).toRingHom

/-- Evaluating at a point `v` after `chartRho` is evaluation at the first `t` coordinates of `v` after specializing the base parameters via `evalBase` at the last coordinate. -/
theorem eval_comp_chartRho [IsAlgClosed k] (v : Fin (t + 1) → k) :
    (MvPolynomial.eval v).comp (chartRho k t) =
      (MvPolynomial.eval (fun i => v i.castSucc)).comp (MvPolynomial.map (evalBase k (v (Fin.last t)))) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · have : (MvPolynomial.eval v).comp (chartBase k t) = evalBase k (v (Fin.last t)) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [chartBase, evalBase]
      · fin_cases i <;> simp [chartBase, evalBase]
    simpa [chartRho] using RingHom.congr_fun this r
  · simp [chartRho]

/-- `ρ♯` sends the pencil norm `N` to the norm form `G` of the local model. -/
theorem chartRho_pencilNorm [IsAlgClosed k] (hnd : αs.Nodup) :
    chartRho k t (Pencil.pencilNorm k f (gOf k αs) t) = pencilNorm αs f t := by
  classical
  refine MvPolynomial.funext fun v => ?_
  have hg : (gOf k αs).Monic := Polynomial.monic_multiset_prod_of_monic _ _
    fun _ _ => Polynomial.monic_X_sub_C _
  have hroots : (gOf k αs).roots = αs := Polynomial.roots_multiset_prod_X_sub_C αs
  have hsep : Squarefree (gOf k αs) := rootPoly_squarefree hnd
  have hspl : (gOf k αs).Splits := rootPoly_splits αs
  have h1 := RingHom.congr_fun (eval_comp_chartRho k t v) (Pencil.pencilNorm k f (gOf k αs) t)
  simp only [RingHom.comp_apply] at h1
  rw [h1]
  unfold Pencil.pencilNorm
  rw [ChowlaAndTwinPrimeOverFqT.map_intervalNormPoly (hg.map _)]
  have e1 : ((gOf k αs).map (algebraMap k (Pencil.BaseRing k))).map (evalBase k (v (Fin.last t))) =
      gOf k αs := by
    rw [Polynomial.map_map]
    convert Polynomial.map_id using 2
    exact RingHom.ext fun r => by simp [evalBase]
  have e2 : (Pencil.pencilBaseElt k f t).map (evalBase k (v (Fin.last t))) =
      f + Polynomial.C (v (Fin.last t)) * Polynomial.X ^ t := by
    have hc : (evalBase k (v (Fin.last t))).comp (algebraMap k (Pencil.BaseRing k)) = RingHom.id k :=
      RingHom.ext fun r => by simp [evalBase]
    have h0 : evalBase k (v (Fin.last t)) (MvPolynomial.X 0) = 1 := by simp [evalBase]
    have h1 : evalBase k (v (Fin.last t)) (MvPolynomial.X 1) = v (Fin.last t) := by simp [evalBase]
    simp only [Pencil.pencilBaseElt, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_map, hc, h0, h1]
    simp
  rw [e1, e2, ChowlaAndTwinPrimeOverFqT.intervalNormPoly_eq_prod hg hsep hspl]
  unfold pencilNorm linForm
  rw [map_multiset_prod, Multiset.map_map, map_prod, Finset.prod, Multiset.toFinset_val, hroots,
    Multiset.dedup_eq_self.2 hnd]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp [Fin.sum_univ_castSucc]
  ring

/-- The closed immersion `ρ : 𝔸^{t+1} ⟶ 𝔸^t × 𝔸²` (`c₁ = 1`). -/
noncomputable def chartRhoSpec : Kummer.affSpace t k ⟶ Spec (CommRingCat.of (Pencil.FibreRing k t)) :=
  Spec.map (CommRingCat.ofHom (chartRho k t))

/-- The square `𝔸^{t+1} → 𝔸^t × 𝔸²`, `𝔸^{t+1} → 𝔸¹ → 𝔸²` is cartesian. -/
theorem isPullback_chartRho :
    IsPullback (chartRhoSpec k t) (Kummer.pencilMap t k)
      (Spec.map (CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t))))
      (sigma k) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_chart k t)).flip

variable [IsAlgClosed k]

/-- The chart `C = 𝔸^{t+1} ×_{𝔸¹} S`. -/
noncomputable abbrev milnorChart : Scheme.{u} :=
  pullback (Kummer.pencilMap t k) (baseToLine k)

/-- `C ⟶ 𝔸^t × 𝔸²`. -/
noncomputable def milnorChartRho : milnorChart k t ⟶ Spec (CommRingCat.of (Pencil.FibreRing k t)) :=
  pullback.fst _ _ ≫ chartRhoSpec k t

/-- The Milnor chart square for `milnorChartRho` is a pullback square over the base change of the pencil. -/
theorem isPullback_milnorChartRho :
    IsPullback (milnorChartRho k t) (pullback.snd (Kummer.pencilMap t k) (baseToLine k))
      (Spec.map (CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t))))
      (baseToPencilBase k) :=
  (IsPullback.of_hasPullback (Kummer.pencilMap t k) (baseToLine k)).paste_horiz
    (isPullback_chartRho k t)

/-- The chart `𝔸^t × 𝔸² ⊂ Xbar`. -/
noncomputable def chartAffineX [IsAlgClosed k] :
    Spec (CommRingCat.of (Pencil.FibreRing k t)) ⟶ (pencilC k αs f t).Xbar :=
  Pencil.chartAffine k t

/-- The affine chart of the pencil compactification is an open immersion. -/
instance [IsAlgClosed k] : IsOpenImmersion (chartAffineX k αs f t) :=
  inferInstanceAs (IsOpenImmersion (Pencil.chartAffine k t))

/-- The affine chart `chartAffineX` lies over the fibre ring of the pencil base. -/
theorem chartAffineX_comp_π [IsAlgClosed k] : chartAffineX k αs f t ≫ (pencilC k αs f t).π =
    Spec.map (CommRingCat.ofHom (algebraMap (Pencil.BaseRing k) (Pencil.FibreRing k t))) :=
  Pencil.chartAffine_comp_π k t

/-- The chart map `c : C ⟶ X`. -/
noncomputable def milnorChartHom : milnorChart k t ⟶ famX k αs f t :=
  pullback.lift (milnorChartRho k t ≫ chartAffineX k αs f t)
    (pullback.snd (Kummer.pencilMap t k) (baseToLine k)) (by
      rw [Category.assoc, chartAffineX_comp_π]
      exact (isPullback_milnorChartRho k t).w)

/-- The chart map composed with the family projection `famF` is the second pullback projection. -/
theorem milnorChartHom_comp_famF :
    milnorChartHom k αs f t ≫ famF k αs f t = pullback.snd (Kummer.pencilMap t k) (baseToLine k) :=
  pullback.lift_snd _ _ _

/-- The chart map composed with the first pullback projection factors through `milnorChartRho` and the affine chart. -/
theorem milnorChartHom_comp_fst :
    milnorChartHom k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k) =
      milnorChartRho k t ≫ chartAffineX k αs f t :=
  pullback.lift_fst _ _ _

/-- The Milnor chart is a pullback of the affine chart along `milnorChartRho`. -/
theorem isPullback_milnorChartHom :
    IsPullback (milnorChartHom k αs f t) (milnorChartRho k t)
      (pullback.fst (pencilC k αs f t).π (baseToPencilBase k)) (chartAffineX k αs f t) := by
  refine IsPullback.of_right (h₁₂ := famF k αs f t) (v₁₃ := baseToPencilBase k)
    (h₂₂ := (pencilC k αs f t).π) ?_ (milnorChartHom_comp_fst k αs f t) ?_
  · rw [milnorChartHom_comp_famF]
    have := (isPullback_milnorChartRho k t).flip
    rw [← chartAffineX_comp_π k αs f t] at this
    exact this
  · exact (IsPullback.of_hasPullback (pencilC k αs f t).π (baseToPencilBase k)).flip

/-- The Milnor chart map is an open immersion. -/
instance : IsOpenImmersion (milnorChartHom k αs f t) :=
  MorphismProperty.of_isPullback (isPullback_milnorChartHom k αs f t).flip inferInstance

/-- The Milnor chart square over `famF` is a pullback square. -/
theorem isPullback_milnorChartHom_famF :
    IsPullback (pullback.fst (Kummer.pencilMap t k) (baseToLine k))
      (milnorChartHom k αs f t ≫ famF k αs f t) (Kummer.pencilMap t k) (baseToLine k) := by
  rw [milnorChartHom_comp_famF]
  exact IsPullback.of_hasPullback _ _

/-- The ring map `k[c₁,c₂][h][1/N] → k[x₀,…,x_t][1/G]` induced by `ρ♯` (`N ↦ G`). -/
noncomputable def milnorPsi (hnd : αs.Nodup) :
    Pencil.AffineRing k f (gOf k αs) t →+* PrincipalOpenRing k (t + 1) (pencilNorm αs f t) :=
  IsLocalization.Away.lift (Pencil.pencilNorm k f (gOf k αs) t)
    (g := (algebraMap (MvPolynomial (Fin (t + 1)) k)
      (PrincipalOpenRing k (t + 1) (pencilNorm αs f t))).comp (chartRho k t))
    (by
      rw [RingHom.comp_apply, chartRho_pencilNorm k αs f t hnd]
      exact IsLocalization.Away.algebraMap_isUnit _)

/-- `U_G = 𝔸^{t+1} ×_{𝔸^t×𝔸²} 𝒰`. -/
theorem isPullback_milnorPsi (hnd : αs.Nodup) :
    IsPullback (Kummer.openImm (pencilNorm αs f t)) (Spec.map (CommRingCat.ofHom (milnorPsi k αs f t hnd)))
      (chartRhoSpec k t)
      (Spec.map (CommRingCat.ofHom (algebraMap (Pencil.FibreRing k t) (Pencil.AffineRing k f (gOf k αs) t)))) := by
  have hN := chartRho_pencilNorm k αs f t hnd
  haveI : IsLocalization ((Submonoid.powers (Pencil.pencilNorm k f (gOf k αs) t)).map (chartRho k t))
      (PrincipalOpenRing k (t + 1) (pencilNorm αs f t)) := by
    rw [Submonoid.map_powers, hN]
    infer_instance
  have h2 := CommRingCat.isPushout_of_isLocalization (chartRho k t) (milnorPsi k αs f t hnd)
    (RingHom.ext fun x => IsLocalization.lift_eq _ x)
    (Submonoid.powers (Pencil.pencilNorm k f (gOf k αs) t))
  exact isPullback_SpecMap_of_isPushout _ _ _ _ h2

/-- The composite `𝔸^{t+1} ⟶ 𝔸^t × 𝔸² ⊂ Xbar`. -/
noncomputable def milnorPsiX : Kummer.affSpace t k ⟶ (pencilC k αs f t).Xbar :=
  chartRhoSpec k t ≫ chartAffineX k αs f t

/-- The first pullback projection of the Milnor chart, as a composite through the base-change projection and `milnorPsiX`. -/
theorem milnorChartHom_comp_fst_eq :
    milnorChartHom k αs f t ≫ pullback.fst (pencilC k αs f t).π (baseToPencilBase k) =
      pullback.fst (Kummer.pencilMap t k) (baseToLine k) ≫ milnorPsiX k αs f t := by
  rw [milnorChartHom_comp_fst, milnorChartRho, Category.assoc]
  rfl

/-- `U_G = 𝔸^{t+1} ×_{Xbar} 𝒰`. -/
theorem isPullback_milnorPsiX (hnd : αs.Nodup) :
    IsPullback (Kummer.openImm (pencilNorm αs f t))
      (Spec.map (CommRingCat.ofHom (milnorPsi k αs f t hnd))) (milnorPsiX k αs f t)
      (pencilC k αs f t).j := by
  have hb : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap (Pencil.FibreRing k t)
        (Pencil.AffineRing k f (gOf k αs) t)))) (𝟙 _) (chartAffineX k αs f t)
      (pencilC k αs f t).j :=
    IsPullback.of_vert_isIso_mono ⟨rfl⟩
  have := (isPullback_milnorPsi k αs f t hnd).paste_vert hb
  simpa [milnorPsiX] using this

end PencilData
end LocalModel
end ChowlaDraft
